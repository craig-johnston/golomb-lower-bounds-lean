import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226097 : CertTree := (.conflictDup 3 6 7 10)
theorem t226097_ok : checkTreeNode 11 72 16 [1,6,12,14,2,8,3,15,4,5] [] [] t226097 = true := by
  decide +kernel
def t226096 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t226096_ok : checkTreeNode 11 72 16 [1,6,12,14,2,8,3,0,4,5] [15] [] t226096 = true := by
  decide +kernel
def t226095 : CertTree := (.conflictDup 3 7 7 10)
theorem t226095_ok : checkTreeNode 11 72 16 [1,6,12,8,2,11,3,15,4,5] [] [] t226095 = true := by
  decide +kernel
def t226094 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226094_ok : checkTreeNode 11 72 16 [1,6,12,8,2,11,3,0,4,5] [15] [] t226094 = true := by
  decide +kernel
def t220897 : CertTree := (.conflictDup 1 3 7 9)
theorem t220897_ok : checkTreeNode 11 72 15 [1,6,12,0,2,8,3,14,4,5] [] [] t220897 = true := by
  decide +kernel
def t220896 : CertTree := (.branch false t226096 [(7,t226097)])
theorem t220896_ok : checkTreeNode 11 72 15 [1,6,12,14,2,8,3,0,4,5] [] [] t220896 = true := by
  dsimp only [t220896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226096_ok,t226097_ok]
  decide +kernel
def t220895 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t220895_ok : checkTreeNode 11 72 15 [1,6,12,0,2,8,3,0,4,5] [14] [] t220895 = true := by
  decide +kernel
def t220894 : CertTree := (.branch false t226094 [(7,t226095)])
theorem t220894_ok : checkTreeNode 11 72 15 [1,6,12,8,2,11,3,0,4,5] [] [] t220894 = true := by
  dsimp only [t220894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226094_ok,t226095_ok]
  decide +kernel
def t220893 : CertTree := (.conflictDup 4 6 6 9)
theorem t220893_ok : checkTreeNode 11 72 15 [1,5,0,8,2,14,3,9,4,7] [] [] t220893 = true := by
  decide +kernel
def t220892 : CertTree := (.conflictDup 0 3 7 10)
theorem t220892_ok : checkTreeNode 11 72 15 [1,5,14,8,2,0,3,9,4,7] [] [] t220892 = true := by
  decide +kernel
def t220891 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t220891_ok : checkTreeNode 11 72 15 [1,5,0,8,2,0,3,9,4,7] [14] [] t220891 = true := by
  decide +kernel
def t208995 : CertTree := (.branch false t220895 [(3,t220896),(7,t220897)])
theorem t208995_ok : checkTreeNode 11 72 14 [1,6,12,0,2,8,3,0,4,5] [] [] t208995 = true := by
  dsimp only [t208995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220895_ok,t220896_ok,t220897_ok]
  decide +kernel
def t208994 : CertTree := (.advance 5 7 t220894)
theorem t208994_ok : checkTreeNode 11 72 14 [1,6,12,8,2,11,3,0,4,5] [] [] t208994 = true := by
  dsimp only [t208994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220894_ok]
  decide +kernel
def t208993 : CertTree := (.branch false t220891 [(2,t220892),(5,t220893)])
theorem t208993_ok : checkTreeNode 11 72 14 [1,5,0,8,2,0,3,9,4,7] [] [] t208993 = true := by
  dsimp only [t208993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220891_ok,t220892_ok,t220893_ok]
  decide +kernel
def t208992 : CertTree := (.conflictDup 4 6 7 9)
theorem t208992_ok : checkTreeNode 11 72 14 [1,9,0,4,2,13,3,8,7,5] [] [] t208992 = true := by
  decide +kernel
def t208991 : CertTree := (.conflictDup 0 3 6 10)
theorem t208991_ok : checkTreeNode 11 72 14 [1,9,13,4,2,0,3,8,7,5] [] [] t208991 = true := by
  decide +kernel
def t208990 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t208990_ok : checkTreeNode 11 72 14 [1,9,0,4,2,0,3,8,7,5] [13] [] t208990 = true := by
  decide +kernel
def t186310 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t186310_ok : checkTreeNode 11 72 13 [1,6,0,0,2,8,3,12,4,5] [] [] t186310 = true := by
  decide +kernel
def t186309 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t186309_ok : checkTreeNode 11 72 13 [1,6,0,12,2,8,3,0,4,5] [] [] t186309 = true := by
  decide +kernel
def t186308 : CertTree := (.advance 4 7 t208995)
theorem t186308_ok : checkTreeNode 11 72 13 [1,6,12,0,2,8,3,0,4,5] [] [] t186308 = true := by
  dsimp only [t186308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208995_ok]
  decide +kernel
def t186307 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t186307_ok : checkTreeNode 11 72 13 [1,6,0,0,2,8,3,0,4,5] [12] [] t186307 = true := by
  decide +kernel
def t186306 : CertTree := (.conflictDup 5 7 7 9)
theorem t186306_ok : checkTreeNode 11 72 13 [1,6,0,8,2,12,3,11,4,5] [] [] t186306 = true := by
  decide +kernel
def t186305 : CertTree := (.conflictDup 2 4 7 10)
theorem t186305_ok : checkTreeNode 11 72 13 [1,6,12,8,2,0,3,11,4,5] [] [] t186305 = true := by
  decide +kernel
def t186304 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186304_ok : checkTreeNode 11 72 13 [1,6,0,8,2,0,3,11,4,5] [12] [] t186304 = true := by
  decide +kernel
def t186303 : CertTree := (.conflictDup 3 6 7 10)
theorem t186303_ok : checkTreeNode 11 72 13 [1,6,0,8,2,11,3,12,4,5] [] [] t186303 = true := by
  decide +kernel
def t186302 : CertTree := (.advance 4 6 t208994)
theorem t186302_ok : checkTreeNode 11 72 13 [1,6,12,8,2,11,3,0,4,5] [] [] t186302 = true := by
  dsimp only [t186302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208994_ok]
  decide +kernel
def t186301 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t186301_ok : checkTreeNode 11 72 13 [1,6,0,8,2,11,3,0,4,5] [12] [] t186301 = true := by
  decide +kernel
def t186300 : CertTree := (.conflictDup 2 5 7 10)
theorem t186300_ok : checkTreeNode 11 72 13 [1,6,11,8,2,0,3,12,4,5] [] [] t186300 = true := by
  decide +kernel
def t186299 : CertTree := (.conflictDup 1 3 4 7)
theorem t186299_ok : checkTreeNode 11 72 13 [1,6,11,8,2,12,3,0,4,5] [] [] t186299 = true := by
  decide +kernel
def t186298 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186298_ok : checkTreeNode 11 72 13 [1,6,11,8,2,0,3,0,4,5] [12] [] t186298 = true := by
  decide +kernel
def t186297 : CertTree := (.conflictDup 5 7 7 9)
theorem t186297_ok : checkTreeNode 11 72 13 [1,8,0,5,2,12,3,11,4,6] [] [] t186297 = true := by
  decide +kernel
def t186296 : CertTree := (.conflictDup 0 3 7 10)
theorem t186296_ok : checkTreeNode 11 72 13 [1,8,12,5,2,0,3,11,4,6] [] [] t186296 = true := by
  decide +kernel
def t186295 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186295_ok : checkTreeNode 11 72 13 [1,8,0,5,2,0,3,11,4,6] [12] [] t186295 = true := by
  decide +kernel
def t186294 : CertTree := (.conflictDup 4 7 7 9)
theorem t186294_ok : checkTreeNode 11 72 13 [1,8,0,5,2,11,3,12,4,6] [] [] t186294 = true := by
  decide +kernel
def t186293 : CertTree := (.conflictDup 0 3 3 7)
theorem t186293_ok : checkTreeNode 11 72 13 [1,8,12,5,2,11,3,0,4,6] [] [] t186293 = true := by
  decide +kernel
def t186292 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t186292_ok : checkTreeNode 11 72 13 [1,8,0,5,2,11,3,0,4,6] [12] [] t186292 = true := by
  decide +kernel
def t186291 : CertTree := (.advance 7 9 t208993)
theorem t186291_ok : checkTreeNode 11 72 13 [1,5,0,8,2,0,3,9,4,7] [] [] t186291 = true := by
  dsimp only [t186291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208993_ok]
  decide +kernel
def t186290 : CertTree := (.branch false t208990 [(2,t208991),(5,t208992)])
theorem t186290_ok : checkTreeNode 11 72 13 [1,9,0,4,2,0,3,8,7,5] [] [] t186290 = true := by
  dsimp only [t186290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208990_ok,t208991_ok,t208992_ok]
  decide +kernel
def t154994 : CertTree := (.conflictDup 1 4 6 10)
theorem t154994_ok : checkTreeNode 11 72 12 [1,7,6,10,2,0,3,11,4,5] [] [] t154994 = true := by
  decide +kernel
def t154993 : CertTree := (.conflictDup 0 3 5 7)
theorem t154993_ok : checkTreeNode 11 72 12 [1,7,6,10,2,11,3,0,4,5] [] [] t154993 = true := by
  decide +kernel
def t154992 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t154992_ok : checkTreeNode 11 72 12 [1,7,6,10,2,0,3,0,4,5] [11] [] t154992 = true := by
  decide +kernel
def t154991 : CertTree := (.branch false t186307 [(2,t186308),(3,t186309),(7,t186310)])
theorem t154991_ok : checkTreeNode 11 72 12 [1,6,0,0,2,8,3,0,4,5] [] [] t154991 = true := by
  dsimp only [t154991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186307_ok,t186308_ok,t186309_ok,t186310_ok]
  decide +kernel
def t154990 : CertTree := (.branch false t186304 [(2,t186305),(5,t186306)])
theorem t154990_ok : checkTreeNode 11 72 12 [1,6,0,8,2,0,3,11,4,5] [] [] t154990 = true := by
  dsimp only [t154990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186304_ok,t186305_ok,t186306_ok]
  decide +kernel
def t154989 : CertTree := (.branch false t186301 [(2,t186302),(7,t186303)])
theorem t154989_ok : checkTreeNode 11 72 12 [1,6,0,8,2,11,3,0,4,5] [] [] t154989 = true := by
  dsimp only [t154989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186301_ok,t186302_ok,t186303_ok]
  decide +kernel
def t154988 : CertTree := (.branch false t186298 [(5,t186299),(7,t186300)])
theorem t154988_ok : checkTreeNode 11 72 12 [1,6,11,8,2,0,3,0,4,5] [] [] t154988 = true := by
  dsimp only [t154988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186298_ok,t186299_ok,t186300_ok]
  decide +kernel
def t154987 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t154987_ok : checkTreeNode 11 72 12 [1,6,0,8,2,0,3,0,4,5] [11] [] t154987 = true := by
  decide +kernel
def t154986 : CertTree := (.conflictDup 2 5 7 10)
theorem t154986_ok : checkTreeNode 11 72 12 [1,6,8,10,2,0,3,11,4,5] [] [] t154986 = true := by
  decide +kernel
def t154985 : CertTree := (.conflictDup 1 3 5 7)
theorem t154985_ok : checkTreeNode 11 72 12 [1,6,8,10,2,11,3,0,4,5] [] [] t154985 = true := by
  decide +kernel
def t154984 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t154984_ok : checkTreeNode 11 72 12 [1,6,8,10,2,0,3,0,4,5] [11] [] t154984 = true := by
  decide +kernel
def t154983 : CertTree := (.branch false t186295 [(2,t186296),(5,t186297)])
theorem t154983_ok : checkTreeNode 11 72 12 [1,8,0,5,2,0,3,11,4,6] [] [] t154983 = true := by
  dsimp only [t154983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186295_ok,t186296_ok,t186297_ok]
  decide +kernel
def t154982 : CertTree := (.branch false t186292 [(2,t186293),(7,t186294)])
theorem t154982_ok : checkTreeNode 11 72 12 [1,8,0,5,2,11,3,0,4,6] [] [] t154982 = true := by
  dsimp only [t154982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186292_ok,t186293_ok,t186294_ok]
  decide +kernel
def t154981 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t154981_ok : checkTreeNode 11 72 12 [1,8,11,5,2,0,3,0,4,6] [] [] t154981 = true := by
  decide +kernel
def t154980 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t154980_ok : checkTreeNode 11 72 12 [1,8,0,5,2,0,3,0,4,6] [11] [] t154980 = true := by
  decide +kernel
def t154979 : CertTree := (.advance 6 8 t186291)
theorem t154979_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,3,9,4,7] [] [] t154979 = true := by
  dsimp only [t154979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186291_ok]
  decide +kernel
def t154978 : CertTree := (.advance 8 10 t186290)
theorem t154978_ok : checkTreeNode 11 72 12 [1,9,0,4,2,0,3,8,7,5] [] [] t154978 = true := by
  dsimp only [t154978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186290_ok]
  decide +kernel
def t154977 : CertTree := (.conflictDup 3 6 7 9)
theorem t154977_ok : checkTreeNode 11 72 12 [1,8,0,4,2,11,3,10,7,5] [] [] t154977 = true := by
  decide +kernel
def t154976 : CertTree := (.conflictDup 2 5 7 9)
theorem t154976_ok : checkTreeNode 11 72 12 [1,8,11,4,2,0,3,10,7,5] [] [] t154976 = true := by
  decide +kernel
def t154975 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154975_ok : checkTreeNode 11 72 12 [1,8,0,4,2,0,3,10,7,5] [11] [] t154975 = true := by
  decide +kernel
def t117393 : CertTree := (.conflictDup 2 4 6 8)
theorem t117393_ok : checkTreeNode 11 72 11 [1,0,7,6,2,0,3,10,4,5] [] [] t117393 = true := by
  decide +kernel
def t117392 : CertTree := (.conflictDup 2 4 5 7)
theorem t117392_ok : checkTreeNode 11 72 11 [1,0,7,6,2,10,3,0,4,5] [] [] t117392 = true := by
  decide +kernel
def t117391 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t117391_ok : checkTreeNode 11 72 11 [1,10,7,6,2,0,3,0,4,5] [] [] t117391 = true := by
  decide +kernel
def t117390 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t117390_ok : checkTreeNode 11 72 11 [1,0,7,6,2,0,3,0,4,5] [10] [] t117390 = true := by
  decide +kernel
def t117389 : CertTree := (.conflictDup 0 3 7 9)
theorem t117389_ok : checkTreeNode 11 72 11 [1,7,6,0,2,0,3,10,4,5] [] [] t117389 = true := by
  decide +kernel
def t117388 : CertTree := (.conflictDup 1 3 5 7)
theorem t117388_ok : checkTreeNode 11 72 11 [1,7,6,0,2,10,3,0,4,5] [] [] t117388 = true := by
  decide +kernel
def t117387 : CertTree := (.branch false t154992 [(5,t154993),(7,t154994)])
theorem t117387_ok : checkTreeNode 11 72 11 [1,7,6,10,2,0,3,0,4,5] [] [] t117387 = true := by
  dsimp only [t117387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154992_ok,t154993_ok,t154994_ok]
  decide +kernel
def t117386 : CertTree := (.dual 10000 [(526,p 0x2a520e44831478a41852082902),(527,p 0xa94838f1cc51a2906),(526,p 0xa92838f1cc5162906)] [])
theorem t117386_ok : checkTreeNode 11 72 11 [1,7,6,0,2,0,3,0,4,5] [10] [] t117386 = true := by
  decide +kernel
def t117385 : CertTree := (.conflictDup 4 6 7 9)
theorem t117385_ok : checkTreeNode 11 72 11 [1,6,0,0,2,10,3,8,4,5] [] [] t117385 = true := by
  decide +kernel
def t117384 : CertTree := (.conflictDup 3 5 7 9)
theorem t117384_ok : checkTreeNode 11 72 11 [1,6,0,10,2,0,3,8,4,5] [] [] t117384 = true := by
  decide +kernel
def t117383 : CertTree := (.conflictDup 0 3 7 10)
theorem t117383_ok : checkTreeNode 11 72 11 [1,6,10,0,2,0,3,8,4,5] [] [] t117383 = true := by
  decide +kernel
def t117382 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117382_ok : checkTreeNode 11 72 11 [1,6,0,0,2,0,3,8,4,5] [10] [] t117382 = true := by
  decide +kernel
def t117381 : CertTree := (.advance 5 7 t154991)
theorem t117381_ok : checkTreeNode 11 72 11 [1,6,0,0,2,8,3,0,4,5] [] [] t117381 = true := by
  dsimp only [t117381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154991_ok]
  decide +kernel
def t117380 : CertTree := (.branch false t154987 [(2,t154988),(5,t154989),(7,t154990)])
theorem t117380_ok : checkTreeNode 11 72 11 [1,6,0,8,2,0,3,0,4,5] [] [] t117380 = true := by
  dsimp only [t117380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154987_ok,t154988_ok,t154989_ok,t154990_ok]
  decide +kernel
def t117379 : CertTree := (.conflictDup 1 3 7 9)
theorem t117379_ok : checkTreeNode 11 72 11 [1,6,8,0,2,0,3,10,4,5] [] [] t117379 = true := by
  decide +kernel
def t117378 : CertTree := (.conflictDup 0 3 4 7)
theorem t117378_ok : checkTreeNode 11 72 11 [1,6,8,0,2,10,3,0,4,5] [] [] t117378 = true := by
  decide +kernel
def t117377 : CertTree := (.branch false t154984 [(5,t154985),(7,t154986)])
theorem t117377_ok : checkTreeNode 11 72 11 [1,6,8,10,2,0,3,0,4,5] [] [] t117377 = true := by
  dsimp only [t117377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154984_ok,t154985_ok,t154986_ok]
  decide +kernel
def t117376 : CertTree := (.dual 10000 [(526,p 0x2a520e44831478a41852082902),(527,p 0xa94838f1cc51a2906),(526,p 0xa92838f1cc5162906)] [])
theorem t117376_ok : checkTreeNode 11 72 11 [1,6,8,0,2,0,3,0,4,5] [10] [] t117376 = true := by
  decide +kernel
def t117375 : CertTree := (.branch false t154980 [(2,t154981),(5,t154982),(7,t154983)])
theorem t117375_ok : checkTreeNode 11 72 11 [1,8,0,5,2,0,3,0,4,6] [] [] t117375 = true := by
  dsimp only [t117375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154980_ok,t154981_ok,t154982_ok,t154983_ok]
  decide +kernel
def t117374 : CertTree := (.advance 8 10 t154979)
theorem t117374_ok : checkTreeNode 11 72 11 [1,5,0,8,2,0,3,9,4,7] [] [] t117374 = true := by
  dsimp only [t117374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154979_ok]
  decide +kernel
def t117373 : CertTree := (.advance 6 8 t154978)
theorem t117373_ok : checkTreeNode 11 72 11 [1,9,0,4,2,0,3,8,7,5] [] [] t117373 = true := by
  dsimp only [t117373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154978_ok]
  decide +kernel
def t117372 : CertTree := (.branch false t154975 [(2,t154976),(5,t154977)])
theorem t117372_ok : checkTreeNode 11 72 11 [1,8,0,4,2,0,3,10,7,5] [] [] t117372 = true := by
  dsimp only [t117372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154975_ok,t154976_ok,t154977_ok]
  decide +kernel
def t117371 : CertTree := (.conflictDup 4 6 8 10)
theorem t117371_ok : checkTreeNode 11 72 11 [1,8,0,4,2,10,3,0,7,5] [] [] t117371 = true := by
  decide +kernel
def t117370 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t117370_ok : checkTreeNode 11 72 11 [1,8,10,4,2,0,3,0,7,5] [] [] t117370 = true := by
  decide +kernel
def t117369 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t117369_ok : checkTreeNode 11 72 11 [1,8,0,4,2,0,3,0,7,5] [10] [] t117369 = true := by
  decide +kernel
def t78932 : CertTree := (.branch false t117390 [(1,t117391),(5,t117392),(7,t117393)])
theorem t78932_ok : checkTreeNode 11 72 10 [1,0,7,6,2,0,3,0,4,5] [] [] t78932 = true := by
  dsimp only [t78932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117390_ok,t117391_ok,t117392_ok,t117393_ok]
  decide +kernel
def t78931 : CertTree := (.branch false t117386 [(3,t117387),(5,t117388),(7,t117389)])
theorem t78931_ok : checkTreeNode 11 72 10 [1,7,6,0,2,0,3,0,4,5] [] [] t78931 = true := by
  dsimp only [t78931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117386_ok,t117387_ok,t117388_ok,t117389_ok]
  decide +kernel
def t78930 : CertTree := (.branch false t117382 [(2,t117383),(3,t117384),(5,t117385)])
theorem t78930_ok : checkTreeNode 11 72 10 [1,6,0,0,2,0,3,8,4,5] [] [] t78930 = true := by
  dsimp only [t78930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117382_ok,t117383_ok,t117384_ok,t117385_ok]
  decide +kernel
def t78929 : CertTree := (.advance 4 6 t117381)
theorem t78929_ok : checkTreeNode 11 72 10 [1,6,0,0,2,8,3,0,4,5] [] [] t78929 = true := by
  dsimp only [t78929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117381_ok]
  decide +kernel
def t78928 : CertTree := (.advance 3 5 t117380)
theorem t78928_ok : checkTreeNode 11 72 10 [1,6,0,8,2,0,3,0,4,5] [] [] t78928 = true := by
  dsimp only [t78928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117380_ok]
  decide +kernel
def t78927 : CertTree := (.branch false t117376 [(3,t117377),(5,t117378),(7,t117379)])
theorem t78927_ok : checkTreeNode 11 72 10 [1,6,8,0,2,0,3,0,4,5] [] [] t78927 = true := by
  dsimp only [t78927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117376_ok,t117377_ok,t117378_ok,t117379_ok]
  decide +kernel
def t78926 : CertTree := (.conflictDup 5 7 7 9)
theorem t78926_ok : checkTreeNode 11 72 10 [1,0,0,5,2,9,3,8,4,6] [] [] t78926 = true := by
  decide +kernel
def t78925 : CertTree := (.dual 10 [(2,p 0xf1cc50e1082),(1,p 0xd18c50a1082),(1,p 0xa1082)] [])
theorem t78925_ok : checkTreeNode 11 72 10 [1,0,9,5,2,0,3,8,4,6] [] [] t78925 = true := by
  decide +kernel
def t78924 : CertTree := (.conflictDup 0 2 8 10)
theorem t78924_ok : checkTreeNode 11 72 10 [1,9,0,5,2,0,3,8,4,6] [] [] t78924 = true := by
  decide +kernel
def t78923 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t78923_ok : checkTreeNode 11 72 10 [1,0,0,5,2,0,3,8,4,6] [9] [] t78923 = true := by
  decide +kernel
def t78922 : CertTree := (.advance 8 10 t117375)
theorem t78922_ok : checkTreeNode 11 72 10 [1,8,0,5,2,0,3,0,4,6] [] [] t78922 = true := by
  dsimp only [t78922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117375_ok]
  decide +kernel
def t78921 : CertTree := (.conflictDup 0 3 7 9)
theorem t78921_ok : checkTreeNode 11 72 10 [1,7,5,0,2,0,3,9,4,6] [] [] t78921 = true := by
  decide +kernel
def t78920 : CertTree := (.conflictDup 1 3 5 7)
theorem t78920_ok : checkTreeNode 11 72 10 [1,7,5,0,2,9,3,0,4,6] [] [] t78920 = true := by
  decide +kernel
def t78919 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t78919_ok : checkTreeNode 11 72 10 [1,7,5,9,2,0,3,0,4,6] [] [] t78919 = true := by
  decide +kernel
def t78918 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t78918_ok : checkTreeNode 11 72 10 [1,7,5,0,2,0,3,0,4,6] [9] [] t78918 = true := by
  decide +kernel
def t78917 : CertTree := (.advance 3 5 t117374)
theorem t78917_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,3,9,4,7] [] [] t78917 = true := by
  dsimp only [t78917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117374_ok]
  decide +kernel
def t78916 : CertTree := (.conflictDup 4 6 8 10)
theorem t78916_ok : checkTreeNode 11 72 10 [1,5,0,8,2,9,3,0,4,7] [] [] t78916 = true := by
  decide +kernel
def t78915 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t78915_ok : checkTreeNode 11 72 10 [1,5,9,8,2,0,3,0,4,7] [] [] t78915 = true := by
  decide +kernel
def t78914 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t78914_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,3,0,4,7] [9] [] t78914 = true := by
  decide +kernel
def t78913 : CertTree := (.conflictDup 1 3 7 9)
theorem t78913_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,3,9,4,7] [] [] t78913 = true := by
  decide +kernel
def t78912 : CertTree := (.conflictDup 4 6 8 10)
theorem t78912_ok : checkTreeNode 11 72 10 [1,5,8,0,2,9,3,0,4,7] [] [] t78912 = true := by
  decide +kernel
def t78911 : CertTree := (.conflictDup 3 5 8 10)
theorem t78911_ok : checkTreeNode 11 72 10 [1,5,8,9,2,0,3,0,4,7] [] [] t78911 = true := by
  decide +kernel
def t78910 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t78910_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,3,0,4,7] [9] [] t78910 = true := by
  decide +kernel
def t78909 : CertTree := (.conflictDup 5 7 8 10)
theorem t78909_ok : checkTreeNode 11 72 10 [1,5,0,0,2,9,3,7,4,8] [] [] t78909 = true := by
  decide +kernel
def t78908 : CertTree := (.conflictDup 3 5 7 9)
theorem t78908_ok : checkTreeNode 11 72 10 [1,5,0,9,2,0,3,7,4,8] [] [] t78908 = true := by
  decide +kernel
def t78907 : CertTree := (.conflictDup 1 3 6 9)
theorem t78907_ok : checkTreeNode 11 72 10 [1,5,9,0,2,0,3,7,4,8] [] [] t78907 = true := by
  decide +kernel
def t78906 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78906_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,3,7,4,8] [9] [] t78906 = true := by
  decide +kernel
def t78905 : CertTree := (.conflictDup 5 7 8 10)
theorem t78905_ok : checkTreeNode 11 72 10 [1,0,0,4,2,9,3,8,7,5] [] [] t78905 = true := by
  decide +kernel
def t78904 : CertTree := (.conflictDup 2 5 7 9)
theorem t78904_ok : checkTreeNode 11 72 10 [1,0,9,4,2,0,3,8,7,5] [] [] t78904 = true := by
  decide +kernel
def t78903 : CertTree := (.advance 0 2 t117373)
theorem t78903_ok : checkTreeNode 11 72 10 [1,9,0,4,2,0,3,8,7,5] [] [] t78903 = true := by
  dsimp only [t78903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117373_ok]
  decide +kernel
def t78902 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t78902_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,3,8,7,5] [9] [] t78902 = true := by
  decide +kernel
def t78901 : CertTree := (.branch false t117369 [(2,t117370),(5,t117371),(7,t117372)])
theorem t78901_ok : checkTreeNode 11 72 10 [1,8,0,4,2,0,3,0,7,5] [] [] t78901 = true := by
  dsimp only [t78901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117369_ok,t117370_ok,t117371_ok,t117372_ok]
  decide +kernel
def t45502 : CertTree := (.advance 8 10 t78932)
theorem t45502_ok : checkTreeNode 11 72 9 [1,0,7,6,2,0,3,0,4,5] [] [] t45502 = true := by
  dsimp only [t45502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78932_ok]
  decide +kernel
def t45501 : CertTree := (.advance 8 10 t78931)
theorem t45501_ok : checkTreeNode 11 72 9 [1,7,6,0,2,0,3,0,4,5] [] [] t45501 = true := by
  dsimp only [t45501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78931_ok]
  decide +kernel
def t45500 : CertTree := (.advance 8 10 t78930)
theorem t45500_ok : checkTreeNode 11 72 9 [1,6,0,0,2,0,3,8,4,5] [] [] t45500 = true := by
  dsimp only [t45500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78930_ok]
  decide +kernel
def t45499 : CertTree := (.advance 8 10 t78929)
theorem t45499_ok : checkTreeNode 11 72 9 [1,6,0,0,2,8,3,0,4,5] [] [] t45499 = true := by
  dsimp only [t45499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78929_ok]
  decide +kernel
def t45498 : CertTree := (.advance 8 10 t78928)
theorem t45498_ok : checkTreeNode 11 72 9 [1,6,0,8,2,0,3,0,4,5] [] [] t45498 = true := by
  dsimp only [t45498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78928_ok]
  decide +kernel
def t45497 : CertTree := (.advance 8 10 t78927)
theorem t45497_ok : checkTreeNode 11 72 9 [1,6,8,0,2,0,3,0,4,5] [] [] t45497 = true := by
  dsimp only [t45497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78927_ok]
  decide +kernel
def t45496 : CertTree := (.dual 10001 [(526,p 0x54a41c990628f2c518828c2),(527,p 0x54a41c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] [])
theorem t45496_ok : checkTreeNode 11 72 9 [1,6,0,0,2,0,3,0,4,5] [8] [] t45496 = true := by
  decide +kernel
def t45495 : CertTree := (.branch false t78923 [(1,t78924),(2,t78925),(5,t78926)])
theorem t45495_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,3,8,4,6] [] [] t45495 = true := by
  dsimp only [t45495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78923_ok,t78924_ok,t78925_ok,t78926_ok]
  decide +kernel
def t45494 : CertTree := (.conflictDup 4 6 8 10)
theorem t45494_ok : checkTreeNode 11 72 9 [1,0,0,5,2,8,3,0,4,6] [] [] t45494 = true := by
  decide +kernel
def t45493 : CertTree := (.dual 40 [(2,p 0x2a520e548314398818c3162882),(3,p 0x1529071e398a1cc4162882)] [])
theorem t45493_ok : checkTreeNode 11 72 9 [1,0,8,5,2,0,3,0,4,6] [] [] t45493 = true := by
  decide +kernel
def t45492 : CertTree := (.advance 0 2 t78922)
theorem t45492_ok : checkTreeNode 11 72 9 [1,8,0,5,2,0,3,0,4,6] [] [] t45492 = true := by
  dsimp only [t45492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78922_ok]
  decide +kernel
def t45491 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t45491_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,3,0,4,6] [8] [] t45491 = true := by
  decide +kernel
def t45490 : CertTree := (.branch false t78918 [(3,t78919),(5,t78920),(7,t78921)])
theorem t45490_ok : checkTreeNode 11 72 9 [1,7,5,0,2,0,3,0,4,6] [] [] t45490 = true := by
  dsimp only [t45490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78918_ok,t78919_ok,t78920_ok,t78921_ok]
  decide +kernel
def t45489 : CertTree := (.conflictDup 0 3 8 10)
theorem t45489_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,3,0,4,8] [] [] t45489 = true := by
  decide +kernel
def t45488 : CertTree := (.conflictDup 0 3 7 9)
theorem t45488_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,3,8,4,0] [] [] t45488 = true := by
  decide +kernel
def t45487 : CertTree := (.conflictDup 1 3 5 7)
theorem t45487_ok : checkTreeNode 11 72 9 [1,6,5,0,2,8,3,0,4,0] [] [] t45487 = true := by
  decide +kernel
def t45486 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t45486_ok : checkTreeNode 11 72 9 [1,6,5,8,2,0,3,0,4,0] [] [] t45486 = true := by
  decide +kernel
def t45485 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45485_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,3,0,4,0] [8] [] t45485 = true := by
  decide +kernel
def t45484 : CertTree := (.conflictDup 6 8 8 10)
theorem t45484_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,3,8,4,7] [] [] t45484 = true := by
  decide +kernel
def t45483 : CertTree := (.conflictDup 5 7 8 10)
theorem t45483_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,3,0,4,7] [] [] t45483 = true := by
  decide +kernel
def t45482 : CertTree := (.branch false t78914 [(2,t78915),(5,t78916),(7,t78917)])
theorem t45482_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,3,0,4,7] [] [] t45482 = true := by
  dsimp only [t45482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78914_ok,t78915_ok,t78916_ok,t78917_ok]
  decide +kernel
def t45481 : CertTree := (.branch false t78910 [(3,t78911),(5,t78912),(7,t78913)])
theorem t45481_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,3,0,4,7] [] [] t45481 = true := by
  dsimp only [t45481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78910_ok,t78911_ok,t78912_ok,t78913_ok]
  decide +kernel
def t45480 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45480_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,3,0,4,7] [8] [] t45480 = true := by
  decide +kernel
def t45479 : CertTree := (.branch false t78906 [(2,t78907),(3,t78908),(5,t78909)])
theorem t45479_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,3,7,4,8] [] [] t45479 = true := by
  dsimp only [t45479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78906_ok,t78907_ok,t78908_ok,t78909_ok]
  decide +kernel
def t45478 : CertTree := (.conflictDup 5 7 7 9)
theorem t45478_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,3,7,4,0] [] [] t45478 = true := by
  decide +kernel
def t45477 : CertTree := (.conflictDup 3 5 6 8)
theorem t45477_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,3,7,4,0] [] [] t45477 = true := by
  decide +kernel
def t45476 : CertTree := (.conflictDup 0 3 6 9)
theorem t45476_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,3,7,4,0] [] [] t45476 = true := by
  decide +kernel
def t45475 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45475_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,3,7,4,0] [8] [] t45475 = true := by
  decide +kernel
def t45474 : CertTree := (.conflictDup 1 3 8 10)
theorem t45474_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,3,0,4,8] [] [] t45474 = true := by
  decide +kernel
def t45473 : CertTree := (.conflictDup 1 3 7 9)
theorem t45473_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,3,8,4,0] [] [] t45473 = true := by
  decide +kernel
def t45472 : CertTree := (.conflictDup 0 3 4 7)
theorem t45472_ok : checkTreeNode 11 72 9 [1,5,7,0,2,8,3,0,4,0] [] [] t45472 = true := by
  decide +kernel
def t45471 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t45471_ok : checkTreeNode 11 72 9 [1,5,7,8,2,0,3,0,4,0] [] [] t45471 = true := by
  decide +kernel
def t45470 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45470_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,3,0,4,0] [8] [] t45470 = true := by
  decide +kernel
def t45469 : CertTree := (.branch false t78902 [(1,t78903),(2,t78904),(5,t78905)])
theorem t45469_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,3,8,7,5] [] [] t45469 = true := by
  dsimp only [t45469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78902_ok,t78903_ok,t78904_ok,t78905_ok]
  decide +kernel
def t45468 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t45468_ok : checkTreeNode 11 72 9 [1,0,0,4,2,8,3,0,7,5] [] [] t45468 = true := by
  decide +kernel
def t45467 : CertTree := (.conflictDup 2 4 8 10)
theorem t45467_ok : checkTreeNode 11 72 9 [1,0,8,4,2,0,3,0,7,5] [] [] t45467 = true := by
  decide +kernel
def t45466 : CertTree := (.advance 0 2 t78901)
theorem t45466_ok : checkTreeNode 11 72 9 [1,8,0,4,2,0,3,0,7,5] [] [] t45466 = true := by
  dsimp only [t45466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78901_ok]
  decide +kernel
def t45465 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t45465_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,3,0,7,5] [8] [] t45465 = true := by
  decide +kernel
def t22452 : CertTree := (.dual 9998 [(333,p 0xa9462893106962882),(1000,p 0x78e628631058e1882),(1667,p 0x38a1082)] [])
theorem t22452_ok : checkTreeNode 11 72 8 [1,0,0,6,2,0,3,7,4,5] [] [] t22452 = true := by
  decide +kernel
def t22451 : CertTree := (.conflictDup 4 6 8 10)
theorem t22451_ok : checkTreeNode 11 72 8 [1,0,0,6,2,7,3,0,4,5] [] [] t22451 = true := by
  decide +kernel
def t22450 : CertTree := (.advance 3 5 t45502)
theorem t22450_ok : checkTreeNode 11 72 8 [1,0,7,6,2,0,3,0,4,5] [] [] t22450 = true := by
  dsimp only [t22450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45502_ok]
  decide +kernel
def t22449 : CertTree := (.conflictDup 0 2 3 5)
theorem t22449_ok : checkTreeNode 11 72 8 [1,7,0,6,2,0,3,0,4,5] [] [] t22449 = true := by
  decide +kernel
def t22448 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t22448_ok : checkTreeNode 11 72 8 [1,0,0,6,2,0,3,0,4,5] [7] [] t22448 = true := by
  decide +kernel
def t22447 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22447_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,3,7,4,5] [] [] t22447 = true := by
  decide +kernel
def t22446 : CertTree := (.conflictDup 4 6 8 10)
theorem t22446_ok : checkTreeNode 11 72 8 [1,0,6,0,2,7,3,0,4,5] [] [] t22446 = true := by
  decide +kernel
def t22445 : CertTree := (.conflictDup 3 5 8 10)
theorem t22445_ok : checkTreeNode 11 72 8 [1,0,6,7,2,0,3,0,4,5] [] [] t22445 = true := by
  decide +kernel
def t22444 : CertTree := (.advance 0 2 t45501)
theorem t22444_ok : checkTreeNode 11 72 8 [1,7,6,0,2,0,3,0,4,5] [] [] t22444 = true := by
  dsimp only [t22444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45501_ok]
  decide +kernel
def t22443 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22443_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,3,0,4,5] [7] [] t22443 = true := by
  decide +kernel
def t22442 : CertTree := (.branch false t45496 [(2,t45497),(3,t45498),(5,t45499),(7,t45500)])
theorem t22442_ok : checkTreeNode 11 72 8 [1,6,0,0,2,0,3,0,4,5] [] [] t22442 = true := by
  dsimp only [t22442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45496_ok,t45497_ok,t45498_ok,t45499_ok,t45500_ok]
  decide +kernel
def t22441 : CertTree := (.branch false t45491 [(1,t45492),(2,t45493),(5,t45494),(7,t45495)])
theorem t22441_ok : checkTreeNode 11 72 8 [1,0,0,5,2,0,3,0,4,6] [] [] t22441 = true := by
  dsimp only [t22441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45491_ok,t45492_ok,t45493_ok,t45494_ok,t45495_ok]
  decide +kernel
def t22440 : CertTree := (.conflictDup 6 8 8 10)
theorem t22440_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,3,7,4,6] [] [] t22440 = true := by
  decide +kernel
def t22439 : CertTree := (.conflictDup 5 7 8 10)
theorem t22439_ok : checkTreeNode 11 72 8 [1,0,5,0,2,7,3,0,4,6] [] [] t22439 = true := by
  decide +kernel
def t22438 : CertTree := (.dual 8 [(1,p 0x2a520e447314398818c3162882),(1,p 0x4210)] [])
theorem t22438_ok : checkTreeNode 11 72 8 [1,0,5,7,2,0,3,0,4,6] [] [] t22438 = true := by
  decide +kernel
def t22437 : CertTree := (.advance 0 2 t45490)
theorem t22437_ok : checkTreeNode 11 72 8 [1,7,5,0,2,0,3,0,4,6] [] [] t22437 = true := by
  dsimp only [t22437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45490_ok]
  decide +kernel
def t22436 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22436_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,3,0,4,6] [7] [] t22436 = true := by
  decide +kernel
def t22435 : CertTree := (.branch false t45485 [(3,t45486),(5,t45487),(7,t45488),(9,t45489)])
theorem t22435_ok : checkTreeNode 11 72 8 [1,6,5,0,2,0,3,0,4,0] [] [] t22435 = true := by
  dsimp only [t22435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45485_ok,t45486_ok,t45487_ok,t45488_ok,t45489_ok]
  decide +kernel
def t22434 : CertTree := (.branch false t45480 [(2,t45481),(3,t45482),(5,t45483),(7,t45484)])
theorem t22434_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,3,0,4,7] [] [] t22434 = true := by
  dsimp only [t22434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45480_ok,t45481_ok,t45482_ok,t45483_ok,t45484_ok]
  decide +kernel
def t22433 : CertTree := (.branch false t45475 [(2,t45476),(3,t45477),(5,t45478),(9,t45479)])
theorem t22433_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,3,7,4,0] [] [] t22433 = true := by
  dsimp only [t22433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45475_ok,t45476_ok,t45477_ok,t45478_ok,t45479_ok]
  decide +kernel
def t22432 : CertTree := (.dual 4999 [(220,p 0x1529492a520e29061482913c718838c2),(63,p 0x1529492a520e250612828f1c318818c2),(503,p 0x54a524990838b1c318818c2)] [])
theorem t22432_ok : checkTreeNode 11 72 8 [1,5,0,0,2,7,3,0,4,0] [] [] t22432 = true := by
  decide +kernel
def t22431 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t22431_ok : checkTreeNode 11 72 8 [1,5,0,7,2,0,3,0,4,0] [] [] t22431 = true := by
  decide +kernel
def t22430 : CertTree := (.branch false t45470 [(3,t45471),(5,t45472),(7,t45473),(9,t45474)])
theorem t22430_ok : checkTreeNode 11 72 8 [1,5,7,0,2,0,3,0,4,0] [] [] t22430 = true := by
  dsimp only [t22430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45470_ok,t45471_ok,t45472_ok,t45473_ok,t45474_ok]
  decide +kernel
def t22429 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t22429_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,3,0,4,0] [7] [] t22429 = true := by
  decide +kernel
def t22428 : CertTree := (.branch false t45465 [(1,t45466),(2,t45467),(5,t45468),(7,t45469)])
theorem t22428_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,3,0,7,5] [] [] t22428 = true := by
  dsimp only [t22428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45465_ok,t45466_ok,t45467_ok,t45468_ok,t45469_ok]
  decide +kernel
def t22427 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c89062883105962882),(556,p 0x1325280a1082)] [])
theorem t22427_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,3,7,0,5] [] [] t22427 = true := by
  decide +kernel
def t22426 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t22426_ok : checkTreeNode 11 72 8 [1,0,0,4,2,7,3,0,0,5] [] [] t22426 = true := by
  decide +kernel
def t22425 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210)] [])
theorem t22425_ok : checkTreeNode 11 72 8 [1,0,7,4,2,0,3,0,0,5] [] [] t22425 = true := by
  decide +kernel
def t22424 : CertTree := (.dual 10003 [(213,p 0xaaa520e54931449883c518828c2),(851,p 0xaaa520e44831439882c518828c2),(425,p 0x264210),(2341,p 0x4a52)] [])
theorem t22424_ok : checkTreeNode 11 72 8 [1,7,0,4,2,0,3,0,0,5] [] [] t22424 = true := by
  decide +kernel
def t22423 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873106962882),(2,p 0x1554a41c88e62863105922082),(2,p 0x2a52103c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t22423_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,3,0,0,5] [7] [] t22423 = true := by
  decide +kernel
def t8576 : CertTree := (.conflictDup 6 8 8 10)
theorem t8576_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,3,6,4,5] [] [] t8576 = true := by
  decide +kernel
def t8575 : CertTree := (.conflictDup 5 7 8 10)
theorem t8575_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,3,0,4,5] [] [] t8575 = true := by
  decide +kernel
def t8574 : CertTree := (.branch false t22448 [(1,t22449),(2,t22450),(5,t22451),(7,t22452)])
theorem t8574_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,3,0,4,5] [] [] t8574 = true := by
  dsimp only [t8574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22448_ok,t22449_ok,t22450_ok,t22451_ok,t22452_ok]
  decide +kernel
def t8573 : CertTree := (.branch false t22443 [(1,t22444),(3,t22445),(5,t22446),(7,t22447)])
theorem t8573_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,3,0,4,5] [] [] t8573 = true := by
  dsimp only [t8573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22443_ok,t22444_ok,t22445_ok,t22446_ok,t22447_ok]
  decide +kernel
def t8572 : CertTree := (.advance 0 2 t22442)
theorem t8572_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,3,0,4,5] [] [] t8572 = true := by
  dsimp only [t8572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22442_ok]
  decide +kernel
def t8571 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t8571_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,3,0,4,5] [6] [] t8571 = true := by
  decide +kernel
def t8570 : CertTree := (.advance 3 5 t22441)
theorem t8570_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,3,0,4,6] [] [] t8570 = true := by
  dsimp only [t8570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22441_ok]
  decide +kernel
def t8569 : CertTree := (.dual 10000 [(1111,p 0x15294914a40a51c89062883105962882),(556,p 0x294a0a1082)] [])
theorem t8569_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,3,6,4,0] [] [] t8569 = true := by
  decide +kernel
def t8568 : CertTree := (.dual 30 [(1,p 0xa94a49529071483084146962882),(2,p 0x54a524a9483884185922082),(2,p 0xa94a48a42038e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t8568_ok : checkTreeNode 11 72 7 [1,0,0,5,2,6,3,0,4,0] [] [] t8568 = true := by
  decide +kernel
def t8567 : CertTree := (.dual 9998 [(690,p 0x1529492a520e4c8314418818c3162882),(344,p 0xa94a495290722398a1cc4162882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t8567_ok : checkTreeNode 11 72 7 [1,0,6,5,2,0,3,0,4,0] [] [] t8567 = true := by
  decide +kernel
def t8566 : CertTree := (.conflictDup 0 2 3 5)
theorem t8566_ok : checkTreeNode 11 72 7 [1,6,0,5,2,0,3,0,4,0] [] [] t8566 = true := by
  decide +kernel
def t8565 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t8565_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,3,0,4,0] [6] [] t8565 = true := by
  decide +kernel
def t8564 : CertTree := (.branch false t22436 [(1,t22437),(3,t22438),(5,t22439),(7,t22440)])
theorem t8564_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,3,0,4,6] [] [] t8564 = true := by
  dsimp only [t8564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22436_ok,t22437_ok,t22438_ok,t22439_ok,t22440_ok]
  decide +kernel
def t8563 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t8563_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,3,6,4,0] [] [] t8563 = true := by
  decide +kernel
def t8562 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t8562_ok : checkTreeNode 11 72 7 [1,0,5,0,2,6,3,0,4,0] [] [] t8562 = true := by
  decide +kernel
def t8561 : CertTree := (.dual 5000 [(156,p 0x1529492a520e548314398818c3162882),(469,p 0x1529492a520e3c7314398818c3162882),(2344,p 0x5294)] [])
theorem t8561_ok : checkTreeNode 11 72 7 [1,0,5,6,2,0,3,0,4,0] [] [] t8561 = true := by
  decide +kernel
def t8560 : CertTree := (.advance 0 2 t22435)
theorem t8560_ok : checkTreeNode 11 72 7 [1,6,5,0,2,0,3,0,4,0] [] [] t8560 = true := by
  dsimp only [t8560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22435_ok]
  decide +kernel
def t8559 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t8559_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,3,0,4,0] [6] [] t8559 = true := by
  decide +kernel
def t8558 : CertTree := (.branch false t22429 [(2,t22430),(3,t22431),(5,t22432),(7,t22433),(9,t22434)])
theorem t8558_ok : checkTreeNode 11 72 7 [1,5,0,0,2,0,3,0,4,0] [] [] t8558 = true := by
  dsimp only [t8558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22429_ok,t22430_ok,t22431_ok,t22432_ok,t22433_ok,t22434_ok]
  decide +kernel
def t8557 : CertTree := (.dual 10001 [(259,p 0x1120c51a5922082),(689,p 0x1120c51a58e1882),(259,p 0x111cc51a58e1882),(603,p 0xf18c51638e1882),(1121,p 0x1638a1082)] [])
theorem t8557_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,3,4,6,5] [] [] t8557 = true := by
  decide +kernel
def t8556 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t8556_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,3,4,0,5] [] [] t8556 = true := by
  decide +kernel
def t8555 : CertTree := (.dual 10005 [(455,p 0xa94940a49c99262883105962882),(625,p 0xa94940a49c89062873105962882),(284,p 0xa94940949c38a1082),(397,p 0x1525280a1082)] [])
theorem t8555_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,3,4,0,5] [] [] t8555 = true := by
  decide +kernel
def t8554 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483122082)] [])
theorem t8554_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,3,4,0,5] [] [] t8554 = true := by
  decide +kernel
def t8553 : CertTree := (.conflictDup 0 2 6 8)
theorem t8553_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,3,4,0,5] [] [] t8553 = true := by
  decide +kernel
def t8552 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t8552_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,3,4,0,5] [6] [] t8552 = true := by
  decide +kernel
def t8551 : CertTree := (.branch false t22423 [(1,t22424),(2,t22425),(5,t22426),(7,t22427),(8,t22428)])
theorem t8551_ok : checkTreeNode 11 72 7 [1,0,0,4,2,0,3,0,0,5] [] [] t8551 = true := by
  dsimp only [t8551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22423_ok,t22424_ok,t22425_ok,t22426_ok,t22427_ok,t22428_ok]
  decide +kernel
def t2547 : CertTree := (.branch false t8571 [(1,t8572),(2,t8573),(3,t8574),(5,t8575),(7,t8576)])
theorem t2547_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,3,0,4,5] [] [] t2547 = true := by
  dsimp only [t2547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8571_ok,t8572_ok,t8573_ok,t8574_ok,t8575_ok,t8576_ok]
  decide +kernel
def t2546 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t2546_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,3,5,4,0] [] [] t2546 = true := by
  decide +kernel
def t2545 : CertTree := (.dual 10000 [(476,p 0x2a529254a41c520c29051e79a3082),(238,p 0x2a529254a41c4a0c25051e68e1882),(238,p 0x2a52924c941c420c21051a48e1882),(477,p 0x2a529221081238e1882),(238,p 0x2a529210840a1082),(476,p 0x1529490a1082),(3333,p 0x5294)] [])
theorem t2545_ok : checkTreeNode 11 72 6 [1,0,0,0,2,5,3,0,4,0] [] [] t2545 = true := by
  decide +kernel
def t2544 : CertTree := (.branch false t8565 [(1,t8566),(2,t8567),(5,t8568),(7,t8569),(9,t8570)])
theorem t2544_ok : checkTreeNode 11 72 6 [1,0,0,5,2,0,3,0,4,0] [] [] t2544 = true := by
  dsimp only [t2544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8565_ok,t8566_ok,t8567_ok,t8568_ok,t8569_ok,t8570_ok]
  decide +kernel
def t2543 : CertTree := (.branch false t8559 [(1,t8560),(3,t8561),(5,t8562),(7,t8563),(9,t8564)])
theorem t2543_ok : checkTreeNode 11 72 6 [1,0,5,0,2,0,3,0,4,0] [] [] t2543 = true := by
  dsimp only [t2543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8559_ok,t8560_ok,t8561_ok,t8562_ok,t8563_ok,t8564_ok]
  decide +kernel
def t2542 : CertTree := (.advance 0 2 t8558)
theorem t2542_ok : checkTreeNode 11 72 6 [1,5,0,0,2,0,3,0,4,0] [] [] t2542 = true := by
  dsimp only [t2542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8558_ok]
  decide +kernel
def t2541 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e6962882),(2,p 0x54a524a9483911cc51a5922082),(2,p 0x15294914840f18c51638e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t2541_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,3,0,4,0] [5] [] t2541 = true := by
  decide +kernel
def t2540 : CertTree := (.branch false t8552 [(1,t8553),(2,t8554),(3,t8555),(5,t8556),(8,t8557)])
theorem t2540_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,3,4,0,5] [] [] t2540 = true := by
  dsimp only [t2540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8552_ok,t8553_ok,t8554_ok,t8555_ok,t8556_ok,t8557_ok]
  decide +kernel
def t2539 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t2539_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,3,4,5,0] [] [] t2539 = true := by
  decide +kernel
def t2538 : CertTree := (.conflictDup 4 6 6 8)
theorem t2538_ok : checkTreeNode 11 72 6 [1,0,0,0,2,5,3,4,0,0] [] [] t2538 = true := by
  decide +kernel
def t2537 : CertTree := (.conflictDup 3 5 6 8)
theorem t2537_ok : checkTreeNode 11 72 6 [1,0,0,5,2,0,3,4,0,0] [] [] t2537 = true := by
  decide +kernel
def t2536 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t2536_ok : checkTreeNode 11 72 6 [1,0,5,0,2,0,3,4,0,0] [] [] t2536 = true := by
  decide +kernel
def t2535 : CertTree := (.dual 10003 [(268,p 0x2aa94940a49ca9262912c518828c2),(982,p 0x2aa94940a49c890628b2c418820c2),(179,p 0x2aa94940a49c88e628b24318818c2),(625,p 0x5494a42108),(3392,p 0x5294)] [])
theorem t2535_ok : checkTreeNode 11 72 6 [1,5,0,0,2,0,3,4,0,0] [] [] t2535 = true := by
  decide +kernel
def t2534 : CertTree := (.dual 30 [(1,p 0x555292814939520c51e6962882),(2,p 0x55529281493911cc51a5922082),(2,p 0x2aa94940f18c51638e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t2534_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,3,4,0,0] [5] [] t2534 = true := by
  decide +kernel
def t2533 : CertTree := (.advance 3 5 t8551)
theorem t2533_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,3,0,0,5] [] [] t2533 = true := by
  dsimp only [t2533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8551_ok]
  decide +kernel
def t2532 : CertTree := (.dual 10003 [(526,p 0x2a529254a41c99062883106962882),(527,p 0x2a529254a41c89062873105962882),(526,p 0x529421080a1082),(263,p 0x294a0a1082),(5000,p 0x5294)] [])
theorem t2532_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,3,0,5,0] [] [] t2532 = true := by
  decide +kernel
def t2531 : CertTree := (.dual 10002 [(870,p 0x2aa94940a49c99062883106962882),(144,p 0x2aa94940949c68c62863105962882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t2531_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,3,5,0,0] [] [] t2531 = true := by
  decide +kernel
def t2530 : CertTree := (.dual 30 [(1,p 0x1555529071483084146962882),(2,p 0xaaaa9483884185922082),(2,p 0x1554a42038e1882),(1,p 0x1529290a1082),(9,p 0x5294)] [])
theorem t2530_ok : checkTreeNode 11 72 6 [1,0,0,4,2,5,3,0,0,0] [] [] t2530 = true := by
  decide +kernel
def t2529 : CertTree := (.dual 8 [(1,p 0x2aaaa520e3c7314398818c3162882),(1,p 0xaaa4210)] [])
theorem t2529_ok : checkTreeNode 11 72 6 [1,0,5,4,2,0,3,0,0,0] [] [] t2529 = true := by
  decide +kernel
def t2528 : CertTree := (.conflictDup 0 2 3 5)
theorem t2528_ok : checkTreeNode 11 72 6 [1,5,0,4,2,0,3,0,0,0] [] [] t2528 = true := by
  decide +kernel
def t2527 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873106962882),(2,p 0x55554a41c88e62863105922082),(2,p 0xaaa52103c631438e1882),(1,p 0x2a525218c60a1082),(9,p 0x5294)] [])
theorem t2527_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,3,0,0,0] [5] [] t2527 = true := by
  decide +kernel
def t536 : CertTree := (.branch false t2541 [(1,t2542),(2,t2543),(3,t2544),(5,t2545),(7,t2546),(9,t2547)])
theorem t536_ok : checkTreeNode 11 72 5 [1,0,0,0,2,0,3,0,4,0] [] [] t536 = true := by
  dsimp only [t536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2541_ok,t2542_ok,t2543_ok,t2544_ok,t2545_ok,t2546_ok,t2547_ok]
  decide +kernel
def t535 : CertTree := (.branch false t2534 [(1,t2535),(2,t2536),(3,t2537),(5,t2538),(8,t2539),(9,t2540)])
theorem t535_ok : checkTreeNode 11 72 5 [1,0,0,0,2,0,3,4,0,0] [] [] t535 = true := by
  dsimp only [t535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2534_ok,t2535_ok,t2536_ok,t2537_ok,t2538_ok,t2539_ok,t2540_ok]
  decide +kernel
def t534 : CertTree := (.dual 10000 [(476,p 0x55554a41c520c29051e79a3082),(238,p 0x55554a41c4a0c25051e68e1882),(238,p 0x5554c941c420c21051a48e1882),(477,p 0x55521081238e1882),(238,p 0x2a525210840a1082),(476,p 0x1529290a1082),(3333,p 0x5294)] [])
theorem t534_ok : checkTreeNode 11 72 5 [1,0,0,0,2,4,3,0,0,0] [] [] t534 = true := by
  decide +kernel
def t533 : CertTree := (.branch false t2527 [(1,t2528),(2,t2529),(5,t2530),(7,t2531),(8,t2532),(9,t2533)])
theorem t533_ok : checkTreeNode 11 72 5 [1,0,0,4,2,0,3,0,0,0] [] [] t533 = true := by
  dsimp only [t533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2527_ok,t2528_ok,t2529_ok,t2530_ok,t2531_ok,t2532_ok,t2533_ok]
  decide +kernel
end Pure11L72
