import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225381 : CertTree := (.conflictDup 5 7 7 10)
theorem t225381_ok : checkTreeNode 11 72 15 [2,10,0,6,1,14,3,8,5,4] [] [] t225381 = true := by
  decide +kernel
def t225380 : CertTree := (.conflictDup 2 4 6 10)
theorem t225380_ok : checkTreeNode 11 72 15 [2,10,14,6,1,0,3,8,5,4] [] [] t225380 = true := by
  decide +kernel
def t225379 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225379_ok : checkTreeNode 11 72 15 [2,10,0,6,1,0,3,8,5,4] [14] [] t225379 = true := by
  decide +kernel
def t225378 : CertTree := (.conflictDup 0 3 7 9)
theorem t225378_ok : checkTreeNode 11 72 15 [2,5,13,0,1,8,3,14,6,4] [] [] t225378 = true := by
  decide +kernel
def t225377 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t225377_ok : checkTreeNode 11 72 15 [2,5,13,14,1,8,3,0,6,4] [] [] t225377 = true := by
  decide +kernel
def t225376 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t225376_ok : checkTreeNode 11 72 15 [2,5,13,0,1,8,3,0,6,4] [14] [] t225376 = true := by
  decide +kernel
def t219334 : CertTree := (.branch false t225379 [(2,t225380),(5,t225381)])
theorem t219334_ok : checkTreeNode 11 72 14 [2,10,0,6,1,0,3,8,5,4] [] [] t219334 = true := by
  dsimp only [t219334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225379_ok,t225380_ok,t225381_ok]
  decide +kernel
def t219333 : CertTree := (.conflictDup 3 6 7 9)
theorem t219333_ok : checkTreeNode 11 72 14 [2,8,0,6,1,11,3,13,5,4] [] [] t219333 = true := by
  decide +kernel
def t219332 : CertTree := (.conflictDup 1 3 3 7)
theorem t219332_ok : checkTreeNode 11 72 14 [2,8,13,6,1,11,3,0,5,4] [] [] t219332 = true := by
  decide +kernel
def t219331 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219331_ok : checkTreeNode 11 72 14 [2,8,0,6,1,11,3,0,5,4] [13] [] t219331 = true := by
  decide +kernel
def t219330 : CertTree := (.conflictDup 5 7 7 9)
theorem t219330_ok : checkTreeNode 11 72 14 [2,8,0,5,1,13,3,9,7,4] [] [] t219330 = true := by
  decide +kernel
def t219329 : CertTree := (.conflictDup 0 3 6 10)
theorem t219329_ok : checkTreeNode 11 72 14 [2,8,13,5,1,0,3,9,7,4] [] [] t219329 = true := by
  decide +kernel
def t219328 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219328_ok : checkTreeNode 11 72 14 [2,8,0,5,1,0,3,9,7,4] [13] [] t219328 = true := by
  decide +kernel
def t219327 : CertTree := (.dual 2 [(1,p 0x1618c6)] [])
theorem t219327_ok : checkTreeNode 11 72 14 [2,5,0,0,1,8,3,13,6,4] [] [] t219327 = true := by
  decide +kernel
def t219326 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t219326_ok : checkTreeNode 11 72 14 [2,5,0,13,1,8,3,0,6,4] [] [] t219326 = true := by
  decide +kernel
def t219325 : CertTree := (.branch false t225376 [(3,t225377),(7,t225378)])
theorem t219325_ok : checkTreeNode 11 72 14 [2,5,13,0,1,8,3,0,6,4] [] [] t219325 = true := by
  dsimp only [t219325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225376_ok,t225377_ok,t225378_ok]
  decide +kernel
def t219324 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t219324_ok : checkTreeNode 11 72 14 [2,5,0,0,1,8,3,0,6,4] [13] [] t219324 = true := by
  decide +kernel
def t219323 : CertTree := (.conflictDup 3 7 7 10)
theorem t219323_ok : checkTreeNode 11 72 14 [2,5,0,8,1,11,3,13,6,4] [] [] t219323 = true := by
  decide +kernel
def t219322 : CertTree := (.conflictDup 0 3 3 6)
theorem t219322_ok : checkTreeNode 11 72 14 [2,5,13,8,1,11,3,0,6,4] [] [] t219322 = true := by
  decide +kernel
def t219321 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219321_ok : checkTreeNode 11 72 14 [2,5,0,8,1,11,3,0,6,4] [13] [] t219321 = true := by
  decide +kernel
def t219320 : CertTree := (.conflictDup 4 6 7 9)
theorem t219320_ok : checkTreeNode 11 72 14 [2,5,0,10,1,13,3,6,8,4] [] [] t219320 = true := by
  decide +kernel
def t219319 : CertTree := (.conflictDup 1 3 7 10)
theorem t219319_ok : checkTreeNode 11 72 14 [2,5,13,10,1,0,3,6,8,4] [] [] t219319 = true := by
  decide +kernel
def t219318 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219318_ok : checkTreeNode 11 72 14 [2,5,0,10,1,0,3,6,8,4] [13] [] t219318 = true := by
  decide +kernel
def t205985 : CertTree := (.advance 7 9 t219334)
theorem t205985_ok : checkTreeNode 11 72 13 [2,10,0,6,1,0,3,8,5,4] [] [] t205985 = true := by
  dsimp only [t205985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219334_ok]
  decide +kernel
def t205984 : CertTree := (.conflictDup 4 7 7 9)
theorem t205984_ok : checkTreeNode 11 72 13 [2,8,0,6,1,12,3,11,5,4] [] [] t205984 = true := by
  decide +kernel
def t205983 : CertTree := (.conflictDup 1 3 7 10)
theorem t205983_ok : checkTreeNode 11 72 13 [2,8,12,6,1,0,3,11,5,4] [] [] t205983 = true := by
  decide +kernel
def t205982 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t205982_ok : checkTreeNode 11 72 13 [2,8,0,6,1,0,3,11,5,4] [12] [] t205982 = true := by
  decide +kernel
def t205981 : CertTree := (.branch false t219331 [(2,t219332),(7,t219333)])
theorem t205981_ok : checkTreeNode 11 72 13 [2,8,0,6,1,11,3,0,5,4] [] [] t205981 = true := by
  dsimp only [t205981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219331_ok,t219332_ok,t219333_ok]
  decide +kernel
def t205980 : CertTree := (.branch false t219328 [(2,t219329),(5,t219330)])
theorem t205980_ok : checkTreeNode 11 72 13 [2,8,0,5,1,0,3,9,7,4] [] [] t205980 = true := by
  dsimp only [t205980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219328_ok,t219329_ok,t219330_ok]
  decide +kernel
def t205979 : CertTree := (.branch false t219324 [(2,t219325),(3,t219326),(7,t219327)])
theorem t205979_ok : checkTreeNode 11 72 13 [2,5,0,0,1,8,3,0,6,4] [] [] t205979 = true := by
  dsimp only [t205979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219324_ok,t219325_ok,t219326_ok,t219327_ok]
  decide +kernel
def t205978 : CertTree := (.conflictDup 3 6 7 10)
theorem t205978_ok : checkTreeNode 11 72 13 [2,5,0,8,1,12,3,11,6,4] [] [] t205978 = true := by
  decide +kernel
def t205977 : CertTree := (.conflictDup 2 5 7 10)
theorem t205977_ok : checkTreeNode 11 72 13 [2,5,12,8,1,0,3,11,6,4] [] [] t205977 = true := by
  decide +kernel
def t205976 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t205976_ok : checkTreeNode 11 72 13 [2,5,0,8,1,0,3,11,6,4] [12] [] t205976 = true := by
  decide +kernel
def t205975 : CertTree := (.branch false t219321 [(2,t219322),(7,t219323)])
theorem t205975_ok : checkTreeNode 11 72 13 [2,5,0,8,1,11,3,0,6,4] [] [] t205975 = true := by
  dsimp only [t205975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219321_ok,t219322_ok,t219323_ok]
  decide +kernel
def t205974 : CertTree := (.conflictDup 0 3 7 9)
theorem t205974_ok : checkTreeNode 11 72 13 [2,5,11,8,1,0,3,12,6,4] [] [] t205974 = true := by
  decide +kernel
def t205973 : CertTree := (.conflictDup 1 3 4 7)
theorem t205973_ok : checkTreeNode 11 72 13 [2,5,11,8,1,12,3,0,6,4] [] [] t205973 = true := by
  decide +kernel
def t205972 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t205972_ok : checkTreeNode 11 72 13 [2,5,11,8,1,0,3,0,6,4] [12] [] t205972 = true := by
  decide +kernel
def t205971 : CertTree := (.branch false t219318 [(2,t219319),(5,t219320)])
theorem t205971_ok : checkTreeNode 11 72 13 [2,5,0,10,1,0,3,6,8,4] [] [] t205971 = true := by
  dsimp only [t205971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219318_ok,t219319_ok,t219320_ok]
  decide +kernel
def t181167 : CertTree := (.advance 0 2 t205985)
theorem t181167_ok : checkTreeNode 11 72 12 [2,10,0,6,1,0,3,8,5,4] [] [] t181167 = true := by
  dsimp only [t181167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205985_ok]
  decide +kernel
def t181166 : CertTree := (.branch false t205982 [(2,t205983),(5,t205984)])
theorem t181166_ok : checkTreeNode 11 72 12 [2,8,0,6,1,0,3,11,5,4] [] [] t181166 = true := by
  dsimp only [t181166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205982_ok,t205983_ok,t205984_ok]
  decide +kernel
def t181165 : CertTree := (.advance 4 6 t205981)
theorem t181165_ok : checkTreeNode 11 72 12 [2,8,0,6,1,11,3,0,5,4] [] [] t181165 = true := by
  dsimp only [t181165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205981_ok]
  decide +kernel
def t181164 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t181164_ok : checkTreeNode 11 72 12 [2,8,11,6,1,0,3,0,5,4] [] [] t181164 = true := by
  decide +kernel
def t181163 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t181163_ok : checkTreeNode 11 72 12 [2,8,0,6,1,0,3,0,5,4] [11] [] t181163 = true := by
  decide +kernel
def t181162 : CertTree := (.advance 6 8 t205980)
theorem t181162_ok : checkTreeNode 11 72 12 [2,8,0,5,1,0,3,9,7,4] [] [] t181162 = true := by
  dsimp only [t181162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205980_ok]
  decide +kernel
def t181161 : CertTree := (.conflictDup 4 6 8 10)
theorem t181161_ok : checkTreeNode 11 72 12 [2,7,0,5,1,11,3,10,8,4] [] [] t181161 = true := by
  decide +kernel
def t181160 : CertTree := (.conflictDup 1 3 7 9)
theorem t181160_ok : checkTreeNode 11 72 12 [2,7,11,5,1,0,3,10,8,4] [] [] t181160 = true := by
  decide +kernel
def t181159 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181159_ok : checkTreeNode 11 72 12 [2,7,0,5,1,0,3,10,8,4] [11] [] t181159 = true := by
  decide +kernel
def t181158 : CertTree := (.advance 4 7 t205979)
theorem t181158_ok : checkTreeNode 11 72 12 [2,5,0,0,1,8,3,0,6,4] [] [] t181158 = true := by
  dsimp only [t181158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205979_ok]
  decide +kernel
def t181157 : CertTree := (.branch false t205976 [(2,t205977),(5,t205978)])
theorem t181157_ok : checkTreeNode 11 72 12 [2,5,0,8,1,0,3,11,6,4] [] [] t181157 = true := by
  dsimp only [t181157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205976_ok,t205977_ok,t205978_ok]
  decide +kernel
def t181156 : CertTree := (.advance 4 6 t205975)
theorem t181156_ok : checkTreeNode 11 72 12 [2,5,0,8,1,11,3,0,6,4] [] [] t181156 = true := by
  dsimp only [t181156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205975_ok]
  decide +kernel
def t181155 : CertTree := (.branch false t205972 [(5,t205973),(7,t205974)])
theorem t181155_ok : checkTreeNode 11 72 12 [2,5,11,8,1,0,3,0,6,4] [] [] t181155 = true := by
  dsimp only [t181155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205972_ok,t205973_ok,t205974_ok]
  decide +kernel
def t181154 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t181154_ok : checkTreeNode 11 72 12 [2,5,0,8,1,0,3,0,6,4] [11] [] t181154 = true := by
  decide +kernel
def t181153 : CertTree := (.advance 8 10 t205971)
theorem t181153_ok : checkTreeNode 11 72 12 [2,5,0,10,1,0,3,6,8,4] [] [] t181153 = true := by
  dsimp only [t181153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205971_ok]
  decide +kernel
def t181152 : CertTree := (.conflictDup 5 7 8 10)
theorem t181152_ok : checkTreeNode 11 72 12 [2,5,8,0,1,11,3,6,10,4] [] [] t181152 = true := by
  decide +kernel
def t181151 : CertTree := (.conflictDup 2 5 7 10)
theorem t181151_ok : checkTreeNode 11 72 12 [2,5,8,11,1,0,3,6,10,4] [] [] t181151 = true := by
  decide +kernel
def t181150 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t181150_ok : checkTreeNode 11 72 12 [2,5,8,0,1,0,3,6,10,4] [11] [] t181150 = true := by
  decide +kernel
def t147597 : CertTree := (.conflictDup 3 6 7 10)
theorem t147597_ok : checkTreeNode 11 72 11 [2,0,0,6,1,10,3,8,5,4] [] [] t147597 = true := by
  decide +kernel
def t147596 : CertTree := (.conflictDup 2 5 7 10)
theorem t147596_ok : checkTreeNode 11 72 11 [2,0,10,6,1,0,3,8,5,4] [] [] t147596 = true := by
  decide +kernel
def t147595 : CertTree := (.advance 6 8 t181167)
theorem t147595_ok : checkTreeNode 11 72 11 [2,10,0,6,1,0,3,8,5,4] [] [] t147595 = true := by
  dsimp only [t147595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181167_ok]
  decide +kernel
def t147594 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t147594_ok : checkTreeNode 11 72 11 [2,0,0,6,1,0,3,8,5,4] [10] [] t147594 = true := by
  decide +kernel
def t147593 : CertTree := (.conflictDup 2 5 7 9)
theorem t147593_ok : checkTreeNode 11 72 11 [2,0,8,6,1,0,3,10,5,4] [] [] t147593 = true := by
  decide +kernel
def t147592 : CertTree := (.conflictDup 2 4 4 7)
theorem t147592_ok : checkTreeNode 11 72 11 [2,0,8,6,1,10,3,0,5,4] [] [] t147592 = true := by
  decide +kernel
def t147591 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t147591_ok : checkTreeNode 11 72 11 [2,10,8,6,1,0,3,0,5,4] [] [] t147591 = true := by
  decide +kernel
def t147590 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t147590_ok : checkTreeNode 11 72 11 [2,0,8,6,1,0,3,0,5,4] [10] [] t147590 = true := by
  decide +kernel
def t147589 : CertTree := (.branch false t181163 [(2,t181164),(5,t181165),(7,t181166)])
theorem t147589_ok : checkTreeNode 11 72 11 [2,8,0,6,1,0,3,0,5,4] [] [] t147589 = true := by
  dsimp only [t147589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181163_ok,t181164_ok,t181165_ok,t181166_ok]
  decide +kernel
def t147588 : CertTree := (.conflictDup 0 3 7 9)
theorem t147588_ok : checkTreeNode 11 72 11 [2,6,7,0,1,0,3,10,5,4] [] [] t147588 = true := by
  decide +kernel
def t147587 : CertTree := (.conflictDup 1 3 5 7)
theorem t147587_ok : checkTreeNode 11 72 11 [2,6,7,0,1,10,3,0,5,4] [] [] t147587 = true := by
  decide +kernel
def t147586 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t147586_ok : checkTreeNode 11 72 11 [2,6,7,10,1,0,3,0,5,4] [] [] t147586 = true := by
  decide +kernel
def t147585 : CertTree := (.dual 10003 [(667,p 0x2a520e54831478c41852082902),(333,p 0x2a520e44731468a41842082102),(167,p 0x2a520e3c73142908)] [])
theorem t147585_ok : checkTreeNode 11 72 11 [2,6,7,0,1,0,3,0,5,4] [10] [] t147585 = true := by
  decide +kernel
def t147584 : CertTree := (.conflictDup 0 3 7 9)
theorem t147584_ok : checkTreeNode 11 72 11 [2,7,6,0,1,0,3,5,10,4] [] [] t147584 = true := by
  decide +kernel
def t147583 : CertTree := (.conflictDup 1 3 5 7)
theorem t147583_ok : checkTreeNode 11 72 11 [2,7,6,0,1,10,3,5,0,4] [] [] t147583 = true := by
  decide +kernel
def t147582 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t147582_ok : checkTreeNode 11 72 11 [2,7,6,10,1,0,3,5,0,4] [] [] t147582 = true := by
  decide +kernel
def t147581 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t147581_ok : checkTreeNode 11 72 11 [2,7,6,0,1,0,3,5,0,4] [10] [] t147581 = true := by
  decide +kernel
def t147580 : CertTree := (.advance 8 10 t181162)
theorem t147580_ok : checkTreeNode 11 72 11 [2,8,0,5,1,0,3,9,7,4] [] [] t147580 = true := by
  dsimp only [t147580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181162_ok]
  decide +kernel
def t147579 : CertTree := (.branch false t181159 [(2,t181160),(5,t181161)])
theorem t147579_ok : checkTreeNode 11 72 11 [2,7,0,5,1,0,3,10,8,4] [] [] t147579 = true := by
  dsimp only [t147579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181159_ok,t181160_ok,t181161_ok]
  decide +kernel
def t147578 : CertTree := (.dual 10 [(1,p 0x152907108308414420834518828c2),(1,p 0x4210)] [])
theorem t147578_ok : checkTreeNode 11 72 11 [2,7,0,5,1,10,3,0,8,4] [] [] t147578 = true := by
  decide +kernel
def t147577 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t147577_ok : checkTreeNode 11 72 11 [2,7,10,5,1,0,3,0,8,4] [] [] t147577 = true := by
  decide +kernel
def t147576 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t147576_ok : checkTreeNode 11 72 11 [2,7,0,5,1,0,3,0,8,4] [10] [] t147576 = true := by
  decide +kernel
def t147575 : CertTree := (.advance 5 7 t181158)
theorem t147575_ok : checkTreeNode 11 72 11 [2,5,0,0,1,8,3,0,6,4] [] [] t147575 = true := by
  dsimp only [t147575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181158_ok]
  decide +kernel
def t147574 : CertTree := (.branch false t181154 [(2,t181155),(5,t181156),(7,t181157)])
theorem t147574_ok : checkTreeNode 11 72 11 [2,5,0,8,1,0,3,0,6,4] [] [] t147574 = true := by
  dsimp only [t147574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181154_ok,t181155_ok,t181156_ok,t181157_ok]
  decide +kernel
def t147573 : CertTree := (.conflictDup 4 7 7 9)
theorem t147573_ok : checkTreeNode 11 72 11 [2,5,0,0,1,10,3,6,8,4] [] [] t147573 = true := by
  decide +kernel
def t147572 : CertTree := (.advance 3 5 t181153)
theorem t147572_ok : checkTreeNode 11 72 11 [2,5,0,10,1,0,3,6,8,4] [] [] t147572 = true := by
  dsimp only [t147572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181153_ok]
  decide +kernel
def t147571 : CertTree := (.conflictDup 0 3 6 9)
theorem t147571_ok : checkTreeNode 11 72 11 [2,5,10,0,1,0,3,6,8,4] [] [] t147571 = true := by
  decide +kernel
def t147570 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t147570_ok : checkTreeNode 11 72 11 [2,5,0,0,1,0,3,6,8,4] [10] [] t147570 = true := by
  decide +kernel
def t147569 : CertTree := (.branch false t181150 [(3,t181151),(5,t181152)])
theorem t147569_ok : checkTreeNode 11 72 11 [2,5,8,0,1,0,3,6,10,4] [] [] t147569 = true := by
  dsimp only [t147569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181150_ok,t181151_ok,t181152_ok]
  decide +kernel
def t147568 : CertTree := (.conflictDup 1 3 5 7)
theorem t147568_ok : checkTreeNode 11 72 11 [2,5,8,0,1,10,3,6,0,4] [] [] t147568 = true := by
  decide +kernel
def t147567 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t147567_ok : checkTreeNode 11 72 11 [2,5,8,10,1,0,3,6,0,4] [] [] t147567 = true := by
  decide +kernel
def t147566 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t147566_ok : checkTreeNode 11 72 11 [2,5,8,0,1,0,3,6,0,4] [10] [] t147566 = true := by
  decide +kernel
def t108339 : CertTree := (.branch false t147594 [(1,t147595),(2,t147596),(5,t147597)])
theorem t108339_ok : checkTreeNode 11 72 10 [2,0,0,6,1,0,3,8,5,4] [] [] t108339 = true := by
  dsimp only [t108339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147594_ok,t147595_ok,t147596_ok,t147597_ok]
  decide +kernel
def t108338 : CertTree := (.branch false t147590 [(1,t147591),(5,t147592),(7,t147593)])
theorem t108338_ok : checkTreeNode 11 72 10 [2,0,8,6,1,0,3,0,5,4] [] [] t108338 = true := by
  dsimp only [t108338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147590_ok,t147591_ok,t147592_ok,t147593_ok]
  decide +kernel
def t108337 : CertTree := (.advance 0 2 t147589)
theorem t108337_ok : checkTreeNode 11 72 10 [2,8,0,6,1,0,3,0,5,4] [] [] t108337 = true := by
  dsimp only [t108337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147589_ok]
  decide +kernel
def t108336 : CertTree := (.branch false t147585 [(3,t147586),(5,t147587),(7,t147588)])
theorem t108336_ok : checkTreeNode 11 72 10 [2,6,7,0,1,0,3,0,5,4] [] [] t108336 = true := by
  dsimp only [t108336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147585_ok,t147586_ok,t147587_ok,t147588_ok]
  decide +kernel
def t108335 : CertTree := (.branch false t147581 [(3,t147582),(5,t147583),(8,t147584)])
theorem t108335_ok : checkTreeNode 11 72 10 [2,7,6,0,1,0,3,5,0,4] [] [] t108335 = true := by
  dsimp only [t108335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147581_ok,t147582_ok,t147583_ok,t147584_ok]
  decide +kernel
def t108334 : CertTree := (.advance 0 2 t147580)
theorem t108334_ok : checkTreeNode 11 72 10 [2,8,0,5,1,0,3,9,7,4] [] [] t108334 = true := by
  dsimp only [t108334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147580_ok]
  decide +kernel
def t108333 : CertTree := (.conflictDup 0 2 4 6)
theorem t108333_ok : checkTreeNode 11 72 10 [2,8,0,5,1,9,3,0,7,4] [] [] t108333 = true := by
  decide +kernel
def t108332 : CertTree := (.dual 8 [(1,p 0x2a520e4473143988),(1,p 0x8420318c)] [])
theorem t108332_ok : checkTreeNode 11 72 10 [2,8,9,5,1,0,3,0,7,4] [] [] t108332 = true := by
  decide +kernel
def t108331 : CertTree := (.dual 42 [(1,p 0x2a520e54a31451883c618828c2),(3,p 0x2a520e447314398834518828c2)] [])
theorem t108331_ok : checkTreeNode 11 72 10 [2,8,0,5,1,0,3,0,7,4] [9] [] t108331 = true := by
  decide +kernel
def t108330 : CertTree := (.branch false t147576 [(2,t147577),(5,t147578),(7,t147579)])
theorem t108330_ok : checkTreeNode 11 72 10 [2,7,0,5,1,0,3,0,8,4] [] [] t108330 = true := by
  dsimp only [t108330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147576_ok,t147577_ok,t147578_ok,t147579_ok]
  decide +kernel
def t108329 : CertTree := (.conflictDup 0 3 8 10)
theorem t108329_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,3,7,9,4] [] [] t108329 = true := by
  decide +kernel
def t108328 : CertTree := (.conflictDup 4 6 6 8)
theorem t108328_ok : checkTreeNode 11 72 10 [2,6,5,0,1,9,3,7,0,4] [] [] t108328 = true := by
  decide +kernel
def t108327 : CertTree := (.conflictDup 3 5 6 8)
theorem t108327_ok : checkTreeNode 11 72 10 [2,6,5,9,1,0,3,7,0,4] [] [] t108327 = true := by
  decide +kernel
def t108326 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t108326_ok : checkTreeNode 11 72 10 [2,6,5,0,1,0,3,7,0,4] [9] [] t108326 = true := by
  decide +kernel
def t108325 : CertTree := (.conflictDup 4 6 8 10)
theorem t108325_ok : checkTreeNode 11 72 10 [2,5,0,0,1,9,3,8,6,4] [] [] t108325 = true := by
  decide +kernel
def t108324 : CertTree := (.conflictDup 3 5 8 10)
theorem t108324_ok : checkTreeNode 11 72 10 [2,5,0,9,1,0,3,8,6,4] [] [] t108324 = true := by
  decide +kernel
def t108323 : CertTree := (.conflictDup 1 3 7 9)
theorem t108323_ok : checkTreeNode 11 72 10 [2,5,9,0,1,0,3,8,6,4] [] [] t108323 = true := by
  decide +kernel
def t108322 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108322_ok : checkTreeNode 11 72 10 [2,5,0,0,1,0,3,8,6,4] [9] [] t108322 = true := by
  decide +kernel
def t108321 : CertTree := (.advance 8 10 t147575)
theorem t108321_ok : checkTreeNode 11 72 10 [2,5,0,0,1,8,3,0,6,4] [] [] t108321 = true := by
  dsimp only [t108321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147575_ok]
  decide +kernel
def t108320 : CertTree := (.advance 8 10 t147574)
theorem t108320_ok : checkTreeNode 11 72 10 [2,5,0,8,1,0,3,0,6,4] [] [] t108320 = true := by
  dsimp only [t108320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147574_ok]
  decide +kernel
def t108319 : CertTree := (.conflictDup 0 3 7 9)
theorem t108319_ok : checkTreeNode 11 72 10 [2,5,8,0,1,0,3,9,6,4] [] [] t108319 = true := by
  decide +kernel
def t108318 : CertTree := (.conflictDup 4 6 8 10)
theorem t108318_ok : checkTreeNode 11 72 10 [2,5,8,0,1,9,3,0,6,4] [] [] t108318 = true := by
  decide +kernel
def t108317 : CertTree := (.conflictDup 3 5 8 10)
theorem t108317_ok : checkTreeNode 11 72 10 [2,5,8,9,1,0,3,0,6,4] [] [] t108317 = true := by
  decide +kernel
def t108316 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t108316_ok : checkTreeNode 11 72 10 [2,5,8,0,1,0,3,0,6,4] [9] [] t108316 = true := by
  decide +kernel
def t108315 : CertTree := (.branch false t147570 [(2,t147571),(3,t147572),(5,t147573)])
theorem t108315_ok : checkTreeNode 11 72 10 [2,5,0,0,1,0,3,6,8,4] [] [] t108315 = true := by
  dsimp only [t108315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147570_ok,t147571_ok,t147572_ok,t147573_ok]
  decide +kernel
def t108314 : CertTree := (.branch false t147566 [(3,t147567),(5,t147568),(8,t147569)])
theorem t108314_ok : checkTreeNode 11 72 10 [2,5,8,0,1,0,3,6,0,4] [] [] t108314 = true := by
  dsimp only [t108314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147566_ok,t147567_ok,t147568_ok,t147569_ok]
  decide +kernel
def t108313 : CertTree := (.conflictDup 6 8 8 10)
theorem t108313_ok : checkTreeNode 11 72 10 [2,5,6,0,1,0,3,9,8,4] [] [] t108313 = true := by
  decide +kernel
def t108312 : CertTree := (.conflictDup 5 7 8 10)
theorem t108312_ok : checkTreeNode 11 72 10 [2,5,6,0,1,9,3,0,8,4] [] [] t108312 = true := by
  decide +kernel
def t108311 : CertTree := (.dual 8 [(1,p 0x2a520e4473143988),(1,p 0x8420318c)] [])
theorem t108311_ok : checkTreeNode 11 72 10 [2,5,6,9,1,0,3,0,8,4] [] [] t108311 = true := by
  decide +kernel
def t108310 : CertTree := (.dual 7 [(1,p 0x2a520e44731468a41842082102)] [])
theorem t108310_ok : checkTreeNode 11 72 10 [2,5,6,0,1,0,3,0,8,4] [9] [] t108310 = true := by
  decide +kernel
def t68859 : CertTree := (.advance 8 10 t108339)
theorem t68859_ok : checkTreeNode 11 72 9 [2,0,0,6,1,0,3,8,5,4] [] [] t68859 = true := by
  dsimp only [t68859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108339_ok]
  decide +kernel
def t68858 : CertTree := (.conflictDup 4 6 8 10)
theorem t68858_ok : checkTreeNode 11 72 9 [2,0,0,6,1,8,3,0,5,4] [] [] t68858 = true := by
  decide +kernel
def t68857 : CertTree := (.advance 8 10 t108338)
theorem t68857_ok : checkTreeNode 11 72 9 [2,0,8,6,1,0,3,0,5,4] [] [] t68857 = true := by
  dsimp only [t68857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108338_ok]
  decide +kernel
def t68856 : CertTree := (.advance 8 10 t108337)
theorem t68856_ok : checkTreeNode 11 72 9 [2,8,0,6,1,0,3,0,5,4] [] [] t68856 = true := by
  dsimp only [t68856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108337_ok]
  decide +kernel
def t68855 : CertTree := (.dual 10008 [(152,p 0x54a41ca94628a31079a2882),(909,p 0x54a41c88e62873106962082),(1363,p 0x84201084)] [])
theorem t68855_ok : checkTreeNode 11 72 9 [2,0,0,6,1,0,3,0,5,4] [8] [] t68855 = true := by
  decide +kernel
def t68854 : CertTree := (.advance 8 10 t108336)
theorem t68854_ok : checkTreeNode 11 72 9 [2,6,7,0,1,0,3,0,5,4] [] [] t68854 = true := by
  dsimp only [t68854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108336_ok]
  decide +kernel
def t68853 : CertTree := (.advance 0 2 t108335)
theorem t68853_ok : checkTreeNode 11 72 9 [2,7,6,0,1,0,3,5,0,4] [] [] t68853 = true := by
  dsimp only [t68853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108335_ok]
  decide +kernel
def t68852 : CertTree := (.conflictDup 6 8 8 10)
theorem t68852_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,3,8,7,4] [] [] t68852 = true := by
  decide +kernel
def t68851 : CertTree := (.conflictDup 5 7 8 10)
theorem t68851_ok : checkTreeNode 11 72 9 [2,0,0,5,1,8,3,0,7,4] [] [] t68851 = true := by
  decide +kernel
def t68850 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t68850_ok : checkTreeNode 11 72 9 [2,0,8,5,1,0,3,0,7,4] [] [] t68850 = true := by
  decide +kernel
def t68849 : CertTree := (.branch false t108331 [(2,t108332),(5,t108333),(7,t108334)])
theorem t68849_ok : checkTreeNode 11 72 9 [2,8,0,5,1,0,3,0,7,4] [] [] t68849 = true := by
  dsimp only [t68849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108331_ok,t108332_ok,t108333_ok,t108334_ok]
  decide +kernel
def t68848 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68848_ok : checkTreeNode 11 72 9 [2,0,0,5,1,0,3,0,7,4] [8] [] t68848 = true := by
  decide +kernel
def t68847 : CertTree := (.advance 0 2 t108330)
theorem t68847_ok : checkTreeNode 11 72 9 [2,7,0,5,1,0,3,0,8,4] [] [] t68847 = true := by
  dsimp only [t68847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108330_ok]
  decide +kernel
def t68846 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t68846_ok : checkTreeNode 11 72 9 [2,7,0,5,1,0,3,8,0,4] [] [] t68846 = true := by
  decide +kernel
def t68845 : CertTree := (.conflictDup 0 2 4 6)
theorem t68845_ok : checkTreeNode 11 72 9 [2,7,0,5,1,8,3,0,0,4] [] [] t68845 = true := by
  decide +kernel
def t68844 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c73143988),(666,p 0xaaa520e4473143988),(1334,p 0x4a52)] [])
theorem t68844_ok : checkTreeNode 11 72 9 [2,7,8,5,1,0,3,0,0,4] [] [] t68844 = true := by
  decide +kernel
def t68843 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t68843_ok : checkTreeNode 11 72 9 [2,7,0,5,1,0,3,0,0,4] [8] [] t68843 = true := by
  decide +kernel
def t68842 : CertTree := (.conflictDup 0 3 7 9)
theorem t68842_ok : checkTreeNode 11 72 9 [2,7,5,0,1,0,3,8,6,4] [] [] t68842 = true := by
  decide +kernel
def t68841 : CertTree := (.conflictDup 1 3 4 7)
theorem t68841_ok : checkTreeNode 11 72 9 [2,7,5,0,1,8,3,0,6,4] [] [] t68841 = true := by
  decide +kernel
def t68840 : CertTree := (.conflictDup 0 2 3 5)
theorem t68840_ok : checkTreeNode 11 72 9 [2,7,5,8,1,0,3,0,6,4] [] [] t68840 = true := by
  decide +kernel
def t68839 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t68839_ok : checkTreeNode 11 72 9 [2,7,5,0,1,0,3,0,6,4] [8] [] t68839 = true := by
  decide +kernel
def t68838 : CertTree := (.branch false t108326 [(3,t108327),(5,t108328),(8,t108329)])
theorem t68838_ok : checkTreeNode 11 72 9 [2,6,5,0,1,0,3,7,0,4] [] [] t68838 = true := by
  dsimp only [t68838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108326_ok,t108327_ok,t108328_ok,t108329_ok]
  decide +kernel
def t68837 : CertTree := (.branch false t108322 [(2,t108323),(3,t108324),(5,t108325)])
theorem t68837_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,3,8,6,4] [] [] t68837 = true := by
  dsimp only [t68837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108322_ok,t108323_ok,t108324_ok,t108325_ok]
  decide +kernel
def t68836 : CertTree := (.advance 4 6 t108321)
theorem t68836_ok : checkTreeNode 11 72 9 [2,5,0,0,1,8,3,0,6,4] [] [] t68836 = true := by
  dsimp only [t68836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108321_ok]
  decide +kernel
def t68835 : CertTree := (.advance 3 5 t108320)
theorem t68835_ok : checkTreeNode 11 72 9 [2,5,0,8,1,0,3,0,6,4] [] [] t68835 = true := by
  dsimp only [t68835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108320_ok]
  decide +kernel
def t68834 : CertTree := (.branch false t108316 [(3,t108317),(5,t108318),(7,t108319)])
theorem t68834_ok : checkTreeNode 11 72 9 [2,5,8,0,1,0,3,0,6,4] [] [] t68834 = true := by
  dsimp only [t68834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108316_ok,t108317_ok,t108318_ok,t108319_ok]
  decide +kernel
def t68833 : CertTree := (.dual 20 [(1,p 0x54a41ca90628f34518828c2),(1,p 0x54a41c88e628d2c418820c2),(1,p 0xa42078c628b1c318818c2)] [])
theorem t68833_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,3,0,6,4] [8] [] t68833 = true := by
  decide +kernel
def t68832 : CertTree := (.advance 6 8 t108315)
theorem t68832_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,3,6,8,4] [] [] t68832 = true := by
  dsimp only [t68832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108315_ok]
  decide +kernel
def t68831 : CertTree := (.conflictDup 4 6 6 8)
theorem t68831_ok : checkTreeNode 11 72 9 [2,5,0,0,1,8,3,6,0,4] [] [] t68831 = true := by
  decide +kernel
def t68830 : CertTree := (.conflictDup 3 5 6 8)
theorem t68830_ok : checkTreeNode 11 72 9 [2,5,0,8,1,0,3,6,0,4] [] [] t68830 = true := by
  decide +kernel
def t68829 : CertTree := (.advance 6 8 t108314)
theorem t68829_ok : checkTreeNode 11 72 9 [2,5,8,0,1,0,3,6,0,4] [] [] t68829 = true := by
  dsimp only [t68829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108314_ok]
  decide +kernel
def t68828 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t68828_ok : checkTreeNode 11 72 9 [2,5,0,0,1,0,3,6,0,4] [8] [] t68828 = true := by
  decide +kernel
def t68827 : CertTree := (.branch false t108310 [(3,t108311),(5,t108312),(7,t108313)])
theorem t68827_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,3,0,8,4] [] [] t68827 = true := by
  dsimp only [t68827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108310_ok,t108311_ok,t108312_ok,t108313_ok]
  decide +kernel
def t68826 : CertTree := (.conflictDup 1 3 6 8)
theorem t68826_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,3,8,0,4] [] [] t68826 = true := by
  decide +kernel
def t68825 : CertTree := (.conflictDup 1 3 5 7)
theorem t68825_ok : checkTreeNode 11 72 9 [2,5,6,0,1,8,3,0,0,4] [] [] t68825 = true := by
  decide +kernel
def t68824 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t68824_ok : checkTreeNode 11 72 9 [2,5,6,8,1,0,3,0,0,4] [] [] t68824 = true := by
  decide +kernel
def t68823 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t68823_ok : checkTreeNode 11 72 9 [2,5,6,0,1,0,3,0,0,4] [8] [] t68823 = true := by
  decide +kernel
def t37188 : CertTree := (.branch false t68855 [(1,t68856),(2,t68857),(5,t68858),(7,t68859)])
theorem t37188_ok : checkTreeNode 11 72 8 [2,0,0,6,1,0,3,0,5,4] [] [] t37188 = true := by
  dsimp only [t37188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68855_ok,t68856_ok,t68857_ok,t68858_ok,t68859_ok]
  decide +kernel
def t37187 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37187_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,3,7,5,4] [] [] t37187 = true := by
  decide +kernel
def t37186 : CertTree := (.dual 9999 [(769,p 0x2a520e290614828f1c83162882),(769,p 0x421010840e1082),(770,p 0xa1082)] [])
theorem t37186_ok : checkTreeNode 11 72 8 [2,0,6,0,1,7,3,0,5,4] [] [] t37186 = true := by
  decide +kernel
def t37185 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882),(833,p 0x4210)] [])
theorem t37185_ok : checkTreeNode 11 72 8 [2,0,6,7,1,0,3,0,5,4] [] [] t37185 = true := by
  decide +kernel
def t37184 : CertTree := (.conflictDup 0 2 8 10)
theorem t37184_ok : checkTreeNode 11 72 8 [2,7,6,0,1,0,3,0,5,4] [] [] t37184 = true := by
  decide +kernel
def t37183 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37183_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,3,0,5,4] [7] [] t37183 = true := by
  decide +kernel
def t37182 : CertTree := (.dual 4 [(1,p 0x78e628b1c318818c2),(1,p 0x1618c6)] [])
theorem t37182_ok : checkTreeNode 11 72 8 [2,6,0,0,1,0,3,7,5,4] [] [] t37182 = true := by
  decide +kernel
def t37181 : CertTree := (.conflictDup 0 2 4 6)
theorem t37181_ok : checkTreeNode 11 72 8 [2,6,0,0,1,7,3,0,5,4] [] [] t37181 = true := by
  decide +kernel
def t37180 : CertTree := (.conflictDup 0 2 3 5)
theorem t37180_ok : checkTreeNode 11 72 8 [2,6,0,7,1,0,3,0,5,4] [] [] t37180 = true := by
  decide +kernel
def t37179 : CertTree := (.advance 0 2 t68854)
theorem t37179_ok : checkTreeNode 11 72 8 [2,6,7,0,1,0,3,0,5,4] [] [] t37179 = true := by
  dsimp only [t37179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68854_ok]
  decide +kernel
def t37178 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t37178_ok : checkTreeNode 11 72 8 [2,6,0,0,1,0,3,0,5,4] [7] [] t37178 = true := by
  decide +kernel
def t37177 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37177_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,3,5,7,4] [] [] t37177 = true := by
  decide +kernel
def t37176 : CertTree := (.conflictDup 4 6 6 8)
theorem t37176_ok : checkTreeNode 11 72 8 [2,0,6,0,1,7,3,5,0,4] [] [] t37176 = true := by
  decide +kernel
def t37175 : CertTree := (.conflictDup 3 5 6 8)
theorem t37175_ok : checkTreeNode 11 72 8 [2,0,6,7,1,0,3,5,0,4] [] [] t37175 = true := by
  decide +kernel
def t37174 : CertTree := (.advance 6 8 t68853)
theorem t37174_ok : checkTreeNode 11 72 8 [2,7,6,0,1,0,3,5,0,4] [] [] t37174 = true := by
  dsimp only [t37174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68853_ok]
  decide +kernel
def t37173 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t37173_ok : checkTreeNode 11 72 8 [2,0,6,0,1,0,3,5,0,4] [7] [] t37173 = true := by
  decide +kernel
def t37172 : CertTree := (.branch false t68848 [(1,t68849),(2,t68850),(5,t68851),(7,t68852)])
theorem t37172_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,3,0,7,4] [] [] t37172 = true := by
  dsimp only [t37172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68848_ok,t68849_ok,t68850_ok,t68851_ok,t68852_ok]
  decide +kernel
def t37171 : CertTree := (.dual 9 [(1,p 0xa94940a49c89062883105962882),(1,p 0xa4a41084)] [])
theorem t37171_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,3,7,0,4] [] [] t37171 = true := by
  decide +kernel
def t37170 : CertTree := (.dual 10 [(1,p 0x55529071483084146962882),(1,p 0x29290a1082)] [])
theorem t37170_ok : checkTreeNode 11 72 8 [2,0,0,5,1,7,3,0,0,4] [] [] t37170 = true := by
  decide +kernel
def t37169 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t37169_ok : checkTreeNode 11 72 8 [2,0,7,5,1,0,3,0,0,4] [] [] t37169 = true := by
  decide +kernel
def t37168 : CertTree := (.branch false t68843 [(2,t68844),(5,t68845),(7,t68846),(8,t68847)])
theorem t37168_ok : checkTreeNode 11 72 8 [2,7,0,5,1,0,3,0,0,4] [] [] t37168 = true := by
  dsimp only [t37168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68843_ok,t68844_ok,t68845_ok,t68846_ok,t68847_ok]
  decide +kernel
def t37167 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873106962882),(2,p 0x1554a41c88e62863105922082),(2,p 0x2a52103c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t37167_ok : checkTreeNode 11 72 8 [2,0,0,5,1,0,3,0,0,4] [7] [] t37167 = true := by
  decide +kernel
def t37166 : CertTree := (.conflictDup 6 8 8 10)
theorem t37166_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,3,7,6,4] [] [] t37166 = true := by
  decide +kernel
def t37165 : CertTree := (.conflictDup 5 7 8 10)
theorem t37165_ok : checkTreeNode 11 72 8 [2,0,5,0,1,7,3,0,6,4] [] [] t37165 = true := by
  decide +kernel
def t37164 : CertTree := (.dual 10002 [(357,p 0x2a520e4c931439881cc3162882),(714,p 0x1529071e398a1cc4162882),(358,p 0xa94838f1cc50e1882)] [])
theorem t37164_ok : checkTreeNode 11 72 8 [2,0,5,7,1,0,3,0,6,4] [] [] t37164 = true := by
  decide +kernel
def t37163 : CertTree := (.branch false t68839 [(3,t68840),(5,t68841),(7,t68842)])
theorem t37163_ok : checkTreeNode 11 72 8 [2,7,5,0,1,0,3,0,6,4] [] [] t37163 = true := by
  dsimp only [t37163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68839_ok,t68840_ok,t68841_ok,t68842_ok]
  decide +kernel
def t37162 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37162_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,3,0,6,4] [7] [] t37162 = true := by
  decide +kernel
def t37161 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37161_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,3,6,7,4] [] [] t37161 = true := by
  decide +kernel
def t37160 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t37160_ok : checkTreeNode 11 72 8 [2,0,5,0,1,7,3,6,0,4] [] [] t37160 = true := by
  decide +kernel
def t37159 : CertTree := (.dual 9 [(1,p 0x2a5250292722418a20c4162882),(1,p 0xa4a41084)] [])
theorem t37159_ok : checkTreeNode 11 72 8 [2,0,5,7,1,0,3,6,0,4] [] [] t37159 = true := by
  decide +kernel
def t37158 : CertTree := (.conflictDup 0 2 6 8)
theorem t37158_ok : checkTreeNode 11 72 8 [2,7,5,0,1,0,3,6,0,4] [] [] t37158 = true := by
  decide +kernel
def t37157 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t37157_ok : checkTreeNode 11 72 8 [2,0,5,0,1,0,3,6,0,4] [7] [] t37157 = true := by
  decide +kernel
def t37156 : CertTree := (.conflictDup 1 3 8 10)
theorem t37156_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,3,0,7,4] [] [] t37156 = true := by
  decide +kernel
def t37155 : CertTree := (.advance 0 2 t68838)
theorem t37155_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,3,7,0,4] [] [] t37155 = true := by
  dsimp only [t37155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68838_ok]
  decide +kernel
def t37154 : CertTree := (.conflictDup 1 3 4 7)
theorem t37154_ok : checkTreeNode 11 72 8 [2,6,5,0,1,7,3,0,0,4] [] [] t37154 = true := by
  decide +kernel
def t37153 : CertTree := (.conflictDup 0 2 3 5)
theorem t37153_ok : checkTreeNode 11 72 8 [2,6,5,7,1,0,3,0,0,4] [] [] t37153 = true := by
  decide +kernel
def t37152 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t37152_ok : checkTreeNode 11 72 8 [2,6,5,0,1,0,3,0,0,4] [7] [] t37152 = true := by
  decide +kernel
def t37151 : CertTree := (.branch false t68833 [(2,t68834),(3,t68835),(5,t68836),(7,t68837)])
theorem t37151_ok : checkTreeNode 11 72 8 [2,5,0,0,1,0,3,0,6,4] [] [] t37151 = true := by
  dsimp only [t37151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68833_ok,t68834_ok,t68835_ok,t68836_ok,t68837_ok]
  decide +kernel
def t37150 : CertTree := (.branch false t68828 [(2,t68829),(3,t68830),(5,t68831),(8,t68832)])
theorem t37150_ok : checkTreeNode 11 72 8 [2,5,0,0,1,0,3,6,0,4] [] [] t37150 = true := by
  dsimp only [t37150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68828_ok,t68829_ok,t68830_ok,t68831_ok,t68832_ok]
  decide +kernel
def t37149 : CertTree := (.branch false t68823 [(3,t68824),(5,t68825),(7,t68826),(8,t68827)])
theorem t37149_ok : checkTreeNode 11 72 8 [2,5,6,0,1,0,3,0,0,4] [] [] t37149 = true := by
  dsimp only [t37149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68823_ok,t68824_ok,t68825_ok,t68826_ok,t68827_ok]
  decide +kernel
def t17369 : CertTree := (.conflictDup 6 8 8 10)
theorem t17369_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,3,6,5,4] [] [] t17369 = true := by
  decide +kernel
def t17368 : CertTree := (.conflictDup 5 7 8 10)
theorem t17368_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,3,0,5,4] [] [] t17368 = true := by
  decide +kernel
def t17367 : CertTree := (.advance 3 5 t37188)
theorem t17367_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,3,0,5,4] [] [] t17367 = true := by
  dsimp only [t17367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37188_ok]
  decide +kernel
def t17366 : CertTree := (.branch false t37183 [(1,t37184),(3,t37185),(5,t37186),(7,t37187)])
theorem t17366_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,3,0,5,4] [] [] t17366 = true := by
  dsimp only [t17366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37183_ok,t37184_ok,t37185_ok,t37186_ok,t37187_ok]
  decide +kernel
def t17365 : CertTree := (.branch false t37178 [(2,t37179),(3,t37180),(5,t37181),(7,t37182)])
theorem t17365_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,3,0,5,4] [] [] t17365 = true := by
  dsimp only [t17365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37178_ok,t37179_ok,t37180_ok,t37181_ok,t37182_ok]
  decide +kernel
def t17364 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t17364_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,3,0,5,4] [6] [] t17364 = true := by
  decide +kernel
def t17363 : CertTree := (.dual 25 [(1,p 0x1120c51a58e1882),(2,p 0xf1cc51658e1882),(1,p 0xf1cc51658e1082),(2,p 0xf18c51638e1082),(2,p 0x1638a1082)] [])
theorem t17363_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,3,5,6,4] [] [] t17363 = true := by
  decide +kernel
def t17362 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t17362_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,3,5,0,4] [] [] t17362 = true := by
  decide +kernel
def t17361 : CertTree := (.dual 9997 [(588,p 0xa94940a49c99062883105962882),(588,p 0xa94940a49c88e62873105962082),(1177,p 0x94a41084),(1176,p 0x4a52)] [])
theorem t17361_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,3,5,0,4] [] [] t17361 = true := by
  decide +kernel
def t17360 : CertTree := (.branch false t37173 [(1,t37174),(3,t37175),(5,t37176),(8,t37177)])
theorem t17360_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,3,5,0,4] [] [] t17360 = true := by
  dsimp only [t17360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37173_ok,t37174_ok,t37175_ok,t37176_ok,t37177_ok]
  decide +kernel
def t17359 : CertTree := (.conflictDup 0 2 6 8)
theorem t17359_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,3,5,0,4] [] [] t17359 = true := by
  decide +kernel
def t17358 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17358_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,3,5,0,4] [6] [] t17358 = true := by
  decide +kernel
def t17357 : CertTree := (.branch false t37167 [(1,t37168),(2,t37169),(5,t37170),(7,t37171),(8,t37172)])
theorem t17357_ok : checkTreeNode 11 72 7 [2,0,0,5,1,0,3,0,0,4] [] [] t17357 = true := by
  dsimp only [t17357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37167_ok,t37168_ok,t37169_ok,t37170_ok,t37171_ok,t37172_ok]
  decide +kernel
def t17356 : CertTree := (.branch false t37162 [(1,t37163),(3,t37164),(5,t37165),(7,t37166)])
theorem t17356_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,3,0,6,4] [] [] t17356 = true := by
  dsimp only [t17356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37162_ok,t37163_ok,t37164_ok,t37165_ok,t37166_ok]
  decide +kernel
def t17355 : CertTree := (.branch false t37157 [(1,t37158),(3,t37159),(5,t37160),(8,t37161)])
theorem t17355_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,3,6,0,4] [] [] t17355 = true := by
  dsimp only [t17355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37157_ok,t37158_ok,t37159_ok,t37160_ok,t37161_ok]
  decide +kernel
def t17354 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1882),(385,p 0x5252)] [])
theorem t17354_ok : checkTreeNode 11 72 7 [2,0,5,0,1,6,3,0,0,4] [] [] t17354 = true := by
  decide +kernel
def t17353 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882),(1,p 0xaa2420e)] [])
theorem t17353_ok : checkTreeNode 11 72 7 [2,0,5,6,1,0,3,0,0,4] [] [] t17353 = true := by
  decide +kernel
def t17352 : CertTree := (.branch false t37152 [(3,t37153),(5,t37154),(7,t37155),(8,t37156)])
theorem t17352_ok : checkTreeNode 11 72 7 [2,6,5,0,1,0,3,0,0,4] [] [] t17352 = true := by
  dsimp only [t17352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37152_ok,t37153_ok,t37154_ok,t37155_ok,t37156_ok]
  decide +kernel
def t17351 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17351_ok : checkTreeNode 11 72 7 [2,0,5,0,1,0,3,0,0,4] [6] [] t17351 = true := by
  decide +kernel
def t17350 : CertTree := (.advance 0 2 t37151)
theorem t17350_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,3,0,6,4] [] [] t17350 = true := by
  dsimp only [t17350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37151_ok]
  decide +kernel
def t17349 : CertTree := (.advance 0 2 t37150)
theorem t17349_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,3,6,0,4] [] [] t17349 = true := by
  dsimp only [t17349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37150_ok]
  decide +kernel
def t17348 : CertTree := (.conflictDup 0 2 4 6)
theorem t17348_ok : checkTreeNode 11 72 7 [2,5,0,0,1,6,3,0,0,4] [] [] t17348 = true := by
  decide +kernel
def t17347 : CertTree := (.conflictDup 0 2 3 5)
theorem t17347_ok : checkTreeNode 11 72 7 [2,5,0,6,1,0,3,0,0,4] [] [] t17347 = true := by
  decide +kernel
def t17346 : CertTree := (.advance 0 2 t37149)
theorem t17346_ok : checkTreeNode 11 72 7 [2,5,6,0,1,0,3,0,0,4] [] [] t17346 = true := by
  dsimp only [t17346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37149_ok]
  decide +kernel
def t17345 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t17345_ok : checkTreeNode 11 72 7 [2,5,0,0,1,0,3,0,0,4] [6] [] t17345 = true := by
  decide +kernel
def t6144 : CertTree := (.branch false t17364 [(1,t17365),(2,t17366),(3,t17367),(5,t17368),(7,t17369)])
theorem t6144_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,3,0,5,4] [] [] t6144 = true := by
  dsimp only [t6144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17364_ok,t17365_ok,t17366_ok,t17367_ok,t17368_ok,t17369_ok]
  decide +kernel
def t6143 : CertTree := (.branch false t17358 [(1,t17359),(2,t17360),(3,t17361),(5,t17362),(8,t17363)])
theorem t6143_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,3,5,0,4] [] [] t6143 = true := by
  dsimp only [t6143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17358_ok,t17359_ok,t17360_ok,t17361_ok,t17362_ok,t17363_ok]
  decide +kernel
def t6142 : CertTree := (.dual 9996 [(526,p 0x1554a41c520c29052279e3882),(263,p 0x1554a41c520c29051e38e1882),(1053,p 0xa4a438a1082)] [])
theorem t6142_ok : checkTreeNode 11 72 6 [2,0,0,0,1,5,3,0,0,4] [] [] t6142 = true := by
  decide +kernel
def t6141 : CertTree := (.advance 3 5 t17357)
theorem t6141_ok : checkTreeNode 11 72 6 [2,0,0,5,1,0,3,0,0,4] [] [] t6141 = true := by
  dsimp only [t6141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17357_ok]
  decide +kernel
def t6140 : CertTree := (.branch false t17351 [(1,t17352),(3,t17353),(5,t17354),(7,t17355),(8,t17356)])
theorem t6140_ok : checkTreeNode 11 72 6 [2,0,5,0,1,0,3,0,0,4] [] [] t6140 = true := by
  dsimp only [t6140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17351_ok,t17352_ok,t17353_ok,t17354_ok,t17355_ok,t17356_ok]
  decide +kernel
def t6139 : CertTree := (.branch false t17345 [(2,t17346),(3,t17347),(5,t17348),(7,t17349),(8,t17350)])
theorem t6139_ok : checkTreeNode 11 72 6 [2,5,0,0,1,0,3,0,0,4] [] [] t6139 = true := by
  dsimp only [t6139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17345_ok,t17346_ok,t17347_ok,t17348_ok,t17349_ok,t17350_ok]
  decide +kernel
def t6138 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e6962882),(2,p 0x2aa9483911cc51a5922082),(2,p 0xa94840f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t6138_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,3,0,0,4] [5] [] t6138 = true := by
  decide +kernel
def t1709 : CertTree := (.dual 30 [(1,p 0xaaa525055520c51e6962882),(2,p 0xaaa52505511cc51a5922082),(2,p 0xaaa52503cf18c51638e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t1709_ok : checkTreeNode 11 72 5 [2,0,0,0,1,0,0,3,0,0] [4] [] t1709 = true := by
  decide +kernel
def t1708 : CertTree := (.branch false t6138 [(1,t6139),(2,t6140),(3,t6141),(5,t6142),(7,t6143),(8,t6144)])
theorem t1708_ok : checkTreeNode 11 72 5 [2,0,0,0,1,0,3,0,0,4] [] [] t1708 = true := by
  dsimp only [t1708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6138_ok,t6139_ok,t6140_ok,t6141_ok,t6142_ok,t6143_ok,t6144_ok]
  decide +kernel
end Pure11L72
