import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228291 : CertTree := (.conflictDup 3 7 7 9)
theorem t228291_ok : checkTreeNode 11 72 16 [2,4,0,8,1,10,3,15,7,5] [] [] t228291 = true := by
  decide +kernel
def t228290 : CertTree := (.conflictDup 1 3 3 6)
theorem t228290_ok : checkTreeNode 11 72 16 [2,4,15,8,1,10,3,0,7,5] [] [] t228290 = true := by
  decide +kernel
def t228289 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t228289_ok : checkTreeNode 11 72 16 [2,4,0,8,1,10,3,0,7,5] [15] [] t228289 = true := by
  decide +kernel
def t225375 : CertTree := (.branch false t228289 [(2,t228290),(7,t228291)])
theorem t225375_ok : checkTreeNode 11 72 15 [2,4,0,8,1,10,3,0,7,5] [] [] t225375 = true := by
  dsimp only [t225375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228289_ok,t228290_ok,t228291_ok]
  decide +kernel
def t225374 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t225374_ok : checkTreeNode 11 72 15 [2,4,0,9,1,14,3,8,5,7] [] [] t225374 = true := by
  decide +kernel
def t225373 : CertTree := (.conflictDup 0 3 7 10)
theorem t225373_ok : checkTreeNode 11 72 15 [2,4,14,9,1,0,3,8,5,7] [] [] t225373 = true := by
  decide +kernel
def t225372 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225372_ok : checkTreeNode 11 72 15 [2,4,0,9,1,0,3,8,5,7] [14] [] t225372 = true := by
  decide +kernel
def t219314 : CertTree := (.conflictDup 3 6 6 10)
theorem t219314_ok : checkTreeNode 11 72 14 [2,4,0,9,1,13,3,8,7,5] [] [] t219314 = true := by
  decide +kernel
def t219313 : CertTree := (.conflictDup 2 5 6 10)
theorem t219313_ok : checkTreeNode 11 72 14 [2,4,13,9,1,0,3,8,7,5] [] [] t219313 = true := by
  decide +kernel
def t219312 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219312_ok : checkTreeNode 11 72 14 [2,4,0,9,1,0,3,8,7,5] [13] [] t219312 = true := by
  decide +kernel
def t219311 : CertTree := (.advance 4 7 t225375)
theorem t219311_ok : checkTreeNode 11 72 14 [2,4,0,8,1,10,3,0,7,5] [] [] t219311 = true := by
  dsimp only [t219311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225375_ok]
  decide +kernel
def t219310 : CertTree := (.branch false t225372 [(2,t225373),(5,t225374)])
theorem t219310_ok : checkTreeNode 11 72 14 [2,4,0,9,1,0,3,8,5,7] [] [] t219310 = true := by
  dsimp only [t219310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225372_ok,t225373_ok,t225374_ok]
  decide +kernel
def t205963 : CertTree := (.conflictDup 4 6 7 9)
theorem t205963_ok : checkTreeNode 11 72 13 [2,6,0,10,1,12,3,4,9,5] [] [] t205963 = true := by
  decide +kernel
def t205962 : CertTree := (.conflictDup 1 3 7 10)
theorem t205962_ok : checkTreeNode 11 72 13 [2,6,12,10,1,0,3,4,9,5] [] [] t205962 = true := by
  decide +kernel
def t205961 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205961_ok : checkTreeNode 11 72 13 [2,6,0,10,1,0,3,4,9,5] [12] [] t205961 = true := by
  decide +kernel
def t205960 : CertTree := (.conflictDup 4 6 6 8)
theorem t205960_ok : checkTreeNode 11 72 13 [2,5,4,0,1,12,3,10,8,6] [] [] t205960 = true := by
  decide +kernel
def t205959 : CertTree := (.conflictDup 0 5 7 10)
theorem t205959_ok : checkTreeNode 11 72 13 [2,5,4,12,1,0,3,10,8,6] [] [] t205959 = true := by
  decide +kernel
def t205958 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205958_ok : checkTreeNode 11 72 13 [2,5,4,0,1,0,3,10,8,6] [12] [] t205958 = true := by
  decide +kernel
def t205957 : CertTree := (.branch false t219312 [(2,t219313),(5,t219314)])
theorem t205957_ok : checkTreeNode 11 72 13 [2,4,0,9,1,0,3,8,7,5] [] [] t205957 = true := by
  dsimp only [t205957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219312_ok,t219313_ok,t219314_ok]
  decide +kernel
def t205956 : CertTree := (.advance 5 7 t219311)
theorem t205956_ok : checkTreeNode 11 72 13 [2,4,0,8,1,10,3,0,7,5] [] [] t205956 = true := by
  dsimp only [t205956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219311_ok]
  decide +kernel
def t205955 : CertTree := (.advance 7 9 t219310)
theorem t205955_ok : checkTreeNode 11 72 13 [2,4,0,9,1,0,3,8,5,7] [] [] t205955 = true := by
  dsimp only [t205955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219310_ok]
  decide +kernel
def t205954 : CertTree := (.conflictDup 5 7 8 10)
theorem t205954_ok : checkTreeNode 11 72 13 [2,4,5,0,1,12,3,10,8,7] [] [] t205954 = true := by
  decide +kernel
def t205953 : CertTree := (.conflictDup 2 5 7 9)
theorem t205953_ok : checkTreeNode 11 72 13 [2,4,5,12,1,0,3,10,8,7] [] [] t205953 = true := by
  decide +kernel
def t205952 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205952_ok : checkTreeNode 11 72 13 [2,4,5,0,1,0,3,10,8,7] [12] [] t205952 = true := by
  decide +kernel
def t181141 : CertTree := (.branch false t205961 [(2,t205962),(5,t205963)])
theorem t181141_ok : checkTreeNode 11 72 12 [2,6,0,10,1,0,3,4,9,5] [] [] t181141 = true := by
  dsimp only [t181141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205961_ok,t205962_ok,t205963_ok]
  decide +kernel
def t181140 : CertTree := (.branch false t205958 [(3,t205959),(5,t205960)])
theorem t181140_ok : checkTreeNode 11 72 12 [2,5,4,0,1,0,3,10,8,6] [] [] t181140 = true := by
  dsimp only [t181140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205958_ok,t205959_ok,t205960_ok]
  decide +kernel
def t181139 : CertTree := (.advance 8 10 t205957)
theorem t181139_ok : checkTreeNode 11 72 12 [2,4,0,9,1,0,3,8,7,5] [] [] t181139 = true := by
  dsimp only [t181139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205957_ok]
  decide +kernel
def t181138 : CertTree := (.conflictDup 4 6 8 10)
theorem t181138_ok : checkTreeNode 11 72 12 [2,4,0,8,1,11,3,10,7,5] [] [] t181138 = true := by
  decide +kernel
def t181137 : CertTree := (.conflictDup 0 3 7 9)
theorem t181137_ok : checkTreeNode 11 72 12 [2,4,11,8,1,0,3,10,7,5] [] [] t181137 = true := by
  decide +kernel
def t181136 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181136_ok : checkTreeNode 11 72 12 [2,4,0,8,1,0,3,10,7,5] [11] [] t181136 = true := by
  decide +kernel
def t181135 : CertTree := (.advance 8 10 t205956)
theorem t181135_ok : checkTreeNode 11 72 12 [2,4,0,8,1,10,3,0,7,5] [] [] t181135 = true := by
  dsimp only [t181135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205956_ok]
  decide +kernel
def t181134 : CertTree := (.advance 8 10 t205955)
theorem t181134_ok : checkTreeNode 11 72 12 [2,4,0,9,1,0,3,8,5,7] [] [] t181134 = true := by
  dsimp only [t181134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205955_ok]
  decide +kernel
def t181133 : CertTree := (.branch false t205952 [(3,t205953),(5,t205954)])
theorem t181133_ok : checkTreeNode 11 72 12 [2,4,5,0,1,0,3,10,8,7] [] [] t181133 = true := by
  dsimp only [t181133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205952_ok,t205953_ok,t205954_ok]
  decide +kernel
def t147555 : CertTree := (.conflictDup 4 7 8 10)
theorem t147555_ok : checkTreeNode 11 72 11 [2,6,0,0,1,10,3,4,9,5] [] [] t147555 = true := by
  decide +kernel
def t147554 : CertTree := (.advance 3 5 t181141)
theorem t147554_ok : checkTreeNode 11 72 11 [2,6,0,10,1,0,3,4,9,5] [] [] t147554 = true := by
  dsimp only [t147554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181141_ok]
  decide +kernel
def t147553 : CertTree := (.conflictDup 0 3 7 10)
theorem t147553_ok : checkTreeNode 11 72 11 [2,6,10,0,1,0,3,4,9,5] [] [] t147553 = true := by
  decide +kernel
def t147552 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t147552_ok : checkTreeNode 11 72 11 [2,6,0,0,1,0,3,4,9,5] [10] [] t147552 = true := by
  decide +kernel
def t147551 : CertTree := (.advance 0 3 t181140)
theorem t147551_ok : checkTreeNode 11 72 11 [2,5,4,0,1,0,3,10,8,6] [] [] t147551 = true := by
  dsimp only [t147551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181140_ok]
  decide +kernel
def t147550 : CertTree := (.conflictDup 4 7 8 10)
theorem t147550_ok : checkTreeNode 11 72 11 [2,5,4,0,1,10,3,0,8,6] [] [] t147550 = true := by
  decide +kernel
def t147549 : CertTree := (.conflictDup 2 4 8 10)
theorem t147549_ok : checkTreeNode 11 72 11 [2,5,4,10,1,0,3,0,8,6] [] [] t147549 = true := by
  decide +kernel
def t147548 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t147548_ok : checkTreeNode 11 72 11 [2,5,4,0,1,0,3,0,8,6] [10] [] t147548 = true := by
  decide +kernel
def t147547 : CertTree := (.advance 6 8 t181139)
theorem t147547_ok : checkTreeNode 11 72 11 [2,4,0,9,1,0,3,8,7,5] [] [] t147547 = true := by
  dsimp only [t147547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181139_ok]
  decide +kernel
def t147546 : CertTree := (.branch false t181136 [(2,t181137),(5,t181138)])
theorem t147546_ok : checkTreeNode 11 72 11 [2,4,0,8,1,0,3,10,7,5] [] [] t147546 = true := by
  dsimp only [t147546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181136_ok,t181137_ok,t181138_ok]
  decide +kernel
def t147545 : CertTree := (.advance 4 6 t181135)
theorem t147545_ok : checkTreeNode 11 72 11 [2,4,0,8,1,10,3,0,7,5] [] [] t147545 = true := by
  dsimp only [t147545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181135_ok]
  decide +kernel
def t147544 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t147544_ok : checkTreeNode 11 72 11 [2,4,10,8,1,0,3,0,7,5] [] [] t147544 = true := by
  decide +kernel
def t147543 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t147543_ok : checkTreeNode 11 72 11 [2,4,0,8,1,0,3,0,7,5] [10] [] t147543 = true := by
  decide +kernel
def t147542 : CertTree := (.advance 6 8 t181134)
theorem t147542_ok : checkTreeNode 11 72 11 [2,4,0,9,1,0,3,8,5,7] [] [] t147542 = true := by
  dsimp only [t147542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181134_ok]
  decide +kernel
def t147541 : CertTree := (.advance 0 3 t181133)
theorem t147541_ok : checkTreeNode 11 72 11 [2,4,5,0,1,0,3,10,8,7] [] [] t147541 = true := by
  dsimp only [t147541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181133_ok]
  decide +kernel
def t147540 : CertTree := (.conflictDup 0 3 4 6)
theorem t147540_ok : checkTreeNode 11 72 11 [2,4,5,0,1,10,3,0,8,7] [] [] t147540 = true := by
  decide +kernel
def t147539 : CertTree := (.conflictDup 2 4 8 10)
theorem t147539_ok : checkTreeNode 11 72 11 [2,4,5,10,1,0,3,0,8,7] [] [] t147539 = true := by
  decide +kernel
def t147538 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t147538_ok : checkTreeNode 11 72 11 [2,4,5,0,1,0,3,0,8,7] [10] [] t147538 = true := by
  decide +kernel
def t108293 : CertTree := (.branch false t147552 [(2,t147553),(3,t147554),(5,t147555)])
theorem t108293_ok : checkTreeNode 11 72 10 [2,6,0,0,1,0,3,4,9,5] [] [] t108293 = true := by
  dsimp only [t108293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147552_ok,t147553_ok,t147554_ok,t147555_ok]
  decide +kernel
def t108292 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t108292_ok : checkTreeNode 11 72 10 [2,6,0,0,1,9,3,4,0,5] [] [] t108292 = true := by
  decide +kernel
def t108291 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t108291_ok : checkTreeNode 11 72 10 [2,6,0,9,1,0,3,4,0,5] [] [] t108291 = true := by
  decide +kernel
def t108290 : CertTree := (.dual 13 [(1,p 0x54a4a0524e44831468a41852082902),(1,p 0x15292814939120c5162906)] [])
theorem t108290_ok : checkTreeNode 11 72 10 [2,6,9,0,1,0,3,4,0,5] [] [] t108290 = true := by
  decide +kernel
def t108289 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t108289_ok : checkTreeNode 11 72 10 [2,6,0,0,1,0,3,4,0,5] [9] [] t108289 = true := by
  decide +kernel
def t108288 : CertTree := (.branch false t147548 [(3,t147549),(5,t147550),(7,t147551)])
theorem t108288_ok : checkTreeNode 11 72 10 [2,5,4,0,1,0,3,0,8,6] [] [] t108288 = true := by
  dsimp only [t108288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147548_ok,t147549_ok,t147550_ok,t147551_ok]
  decide +kernel
def t108287 : CertTree := (.conflictDup 5 7 8 10)
theorem t108287_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,3,8,7,5] [] [] t108287 = true := by
  decide +kernel
def t108286 : CertTree := (.advance 3 5 t147547)
theorem t108286_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,3,8,7,5] [] [] t108286 = true := by
  dsimp only [t108286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147547_ok]
  decide +kernel
def t108285 : CertTree := (.conflictDup 0 3 7 9)
theorem t108285_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,3,8,7,5] [] [] t108285 = true := by
  decide +kernel
def t108284 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108284_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,3,8,7,5] [9] [] t108284 = true := by
  decide +kernel
def t108283 : CertTree := (.branch false t147543 [(2,t147544),(5,t147545),(7,t147546)])
theorem t108283_ok : checkTreeNode 11 72 10 [2,4,0,8,1,0,3,0,7,5] [] [] t108283 = true := by
  dsimp only [t108283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147543_ok,t147544_ok,t147545_ok,t147546_ok]
  decide +kernel
def t108282 : CertTree := (.conflictDup 4 7 8 10)
theorem t108282_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,3,7,8,5] [] [] t108282 = true := by
  decide +kernel
def t108281 : CertTree := (.conflictDup 3 5 6 8)
theorem t108281_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,3,7,8,5] [] [] t108281 = true := by
  decide +kernel
def t108280 : CertTree := (.conflictDup 1 3 8 10)
theorem t108280_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,3,7,8,5] [] [] t108280 = true := by
  decide +kernel
def t108279 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108279_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,3,7,8,5] [9] [] t108279 = true := by
  decide +kernel
def t108278 : CertTree := (.conflictDup 0 3 8 10)
theorem t108278_ok : checkTreeNode 11 72 10 [2,4,8,0,1,0,3,7,9,5] [] [] t108278 = true := by
  decide +kernel
def t108277 : CertTree := (.conflictDup 4 6 6 8)
theorem t108277_ok : checkTreeNode 11 72 10 [2,4,8,0,1,9,3,7,0,5] [] [] t108277 = true := by
  decide +kernel
def t108276 : CertTree := (.conflictDup 3 5 6 8)
theorem t108276_ok : checkTreeNode 11 72 10 [2,4,8,9,1,0,3,7,0,5] [] [] t108276 = true := by
  decide +kernel
def t108275 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t108275_ok : checkTreeNode 11 72 10 [2,4,8,0,1,0,3,7,0,5] [9] [] t108275 = true := by
  decide +kernel
def t108274 : CertTree := (.conflictDup 5 7 8 10)
theorem t108274_ok : checkTreeNode 11 72 10 [2,4,0,0,1,9,3,8,5,7] [] [] t108274 = true := by
  decide +kernel
def t108273 : CertTree := (.advance 3 5 t147542)
theorem t108273_ok : checkTreeNode 11 72 10 [2,4,0,9,1,0,3,8,5,7] [] [] t108273 = true := by
  dsimp only [t108273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147542_ok]
  decide +kernel
def t108272 : CertTree := (.conflictDup 1 3 7 9)
theorem t108272_ok : checkTreeNode 11 72 10 [2,4,9,0,1,0,3,8,5,7] [] [] t108272 = true := by
  decide +kernel
def t108271 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108271_ok : checkTreeNode 11 72 10 [2,4,0,0,1,0,3,8,5,7] [9] [] t108271 = true := by
  decide +kernel
def t108270 : CertTree := (.branch false t147538 [(3,t147539),(5,t147540),(7,t147541)])
theorem t108270_ok : checkTreeNode 11 72 10 [2,4,5,0,1,0,3,0,8,7] [] [] t108270 = true := by
  dsimp only [t108270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147538_ok,t147539_ok,t147540_ok,t147541_ok]
  decide +kernel
def t68802 : CertTree := (.branch false t108289 [(2,t108290),(3,t108291),(5,t108292),(8,t108293)])
theorem t68802_ok : checkTreeNode 11 72 9 [2,6,0,0,1,0,3,4,0,5] [] [] t68802 = true := by
  dsimp only [t68802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108289_ok,t108290_ok,t108291_ok,t108292_ok,t108293_ok]
  decide +kernel
def t68801 : CertTree := (.advance 1 3 t108288)
theorem t68801_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,3,0,8,6] [] [] t68801 = true := by
  dsimp only [t68801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108288_ok]
  decide +kernel
def t68800 : CertTree := (.conflictDup 0 3 6 8)
theorem t68800_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,3,8,0,6] [] [] t68800 = true := by
  decide +kernel
def t68799 : CertTree := (.conflictDup 0 3 5 7)
theorem t68799_ok : checkTreeNode 11 72 9 [2,5,4,0,1,8,3,0,0,6] [] [] t68799 = true := by
  decide +kernel
def t68798 : CertTree := (.conflictDup 1 3 3 5)
theorem t68798_ok : checkTreeNode 11 72 9 [2,5,4,8,1,0,3,0,0,6] [] [] t68798 = true := by
  decide +kernel
def t68797 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t68797_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,3,0,0,6] [8] [] t68797 = true := by
  decide +kernel
def t68796 : CertTree := (.branch false t108284 [(2,t108285),(3,t108286),(5,t108287)])
theorem t68796_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,3,8,7,5] [] [] t68796 = true := by
  dsimp only [t68796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108284_ok,t108285_ok,t108286_ok,t108287_ok]
  decide +kernel
def t68795 : CertTree := (.conflictDup 4 7 8 10)
theorem t68795_ok : checkTreeNode 11 72 9 [2,4,0,0,1,8,3,0,7,5] [] [] t68795 = true := by
  decide +kernel
def t68794 : CertTree := (.advance 3 5 t108283)
theorem t68794_ok : checkTreeNode 11 72 9 [2,4,0,8,1,0,3,0,7,5] [] [] t68794 = true := by
  dsimp only [t68794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108283_ok]
  decide +kernel
def t68793 : CertTree := (.conflictDup 1 3 8 10)
theorem t68793_ok : checkTreeNode 11 72 9 [2,4,8,0,1,0,3,0,7,5] [] [] t68793 = true := by
  decide +kernel
def t68792 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t68792_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,3,0,7,5] [8] [] t68792 = true := by
  decide +kernel
def t68791 : CertTree := (.branch false t108279 [(2,t108280),(3,t108281),(5,t108282)])
theorem t68791_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,3,7,8,5] [] [] t68791 = true := by
  dsimp only [t68791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108279_ok,t108280_ok,t108281_ok,t108282_ok]
  decide +kernel
def t68790 : CertTree := (.dual 9998 [(571,p 0x54a4a0524e292614928f34618830c2),(858,p 0xa94940d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t68790_ok : checkTreeNode 11 72 9 [2,4,0,0,1,8,3,7,0,5] [] [] t68790 = true := by
  decide +kernel
def t68789 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t68789_ok : checkTreeNode 11 72 9 [2,4,0,8,1,0,3,7,0,5] [] [] t68789 = true := by
  decide +kernel
def t68788 : CertTree := (.branch false t108275 [(3,t108276),(5,t108277),(8,t108278)])
theorem t68788_ok : checkTreeNode 11 72 9 [2,4,8,0,1,0,3,7,0,5] [] [] t68788 = true := by
  dsimp only [t68788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108275_ok,t108276_ok,t108277_ok,t108278_ok]
  decide +kernel
def t68787 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t68787_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,3,7,0,5] [8] [] t68787 = true := by
  decide +kernel
def t68786 : CertTree := (.conflictDup 0 3 8 10)
theorem t68786_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,3,0,8,5] [] [] t68786 = true := by
  decide +kernel
def t68785 : CertTree := (.conflictDup 1 3 6 8)
theorem t68785_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,3,8,0,5] [] [] t68785 = true := by
  decide +kernel
def t68784 : CertTree := (.conflictDup 1 3 5 7)
theorem t68784_ok : checkTreeNode 11 72 9 [2,4,7,0,1,8,3,0,0,5] [] [] t68784 = true := by
  decide +kernel
def t68783 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t68783_ok : checkTreeNode 11 72 9 [2,4,7,8,1,0,3,0,0,5] [] [] t68783 = true := by
  decide +kernel
def t68782 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t68782_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,3,0,0,5] [8] [] t68782 = true := by
  decide +kernel
def t68781 : CertTree := (.branch false t108271 [(2,t108272),(3,t108273),(5,t108274)])
theorem t68781_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,3,8,5,7] [] [] t68781 = true := by
  dsimp only [t68781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108271_ok,t108272_ok,t108273_ok,t108274_ok]
  decide +kernel
def t68780 : CertTree := (.conflictDup 4 7 8 10)
theorem t68780_ok : checkTreeNode 11 72 9 [2,4,0,0,1,8,3,0,5,7] [] [] t68780 = true := by
  decide +kernel
def t68779 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t68779_ok : checkTreeNode 11 72 9 [2,4,0,8,1,0,3,0,5,7] [] [] t68779 = true := by
  decide +kernel
def t68778 : CertTree := (.conflictDup 1 3 8 10)
theorem t68778_ok : checkTreeNode 11 72 9 [2,4,8,0,1,0,3,0,5,7] [] [] t68778 = true := by
  decide +kernel
def t68777 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t68777_ok : checkTreeNode 11 72 9 [2,4,0,0,1,0,3,0,5,7] [8] [] t68777 = true := by
  decide +kernel
def t68776 : CertTree := (.conflictDup 0 3 8 10)
theorem t68776_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,3,0,5,8] [] [] t68776 = true := by
  decide +kernel
def t68775 : CertTree := (.conflictDup 0 3 7 9)
theorem t68775_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,3,8,5,0] [] [] t68775 = true := by
  decide +kernel
def t68774 : CertTree := (.conflictDup 1 3 5 7)
theorem t68774_ok : checkTreeNode 11 72 9 [2,4,7,0,1,8,3,0,5,0] [] [] t68774 = true := by
  decide +kernel
def t68773 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t68773_ok : checkTreeNode 11 72 9 [2,4,7,8,1,0,3,0,5,0] [] [] t68773 = true := by
  decide +kernel
def t68772 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t68772_ok : checkTreeNode 11 72 9 [2,4,7,0,1,0,3,0,5,0] [8] [] t68772 = true := by
  decide +kernel
def t68771 : CertTree := (.advance 1 3 t108270)
theorem t68771_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,3,0,8,7] [] [] t68771 = true := by
  dsimp only [t68771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108270_ok]
  decide +kernel
def t68770 : CertTree := (.conflictDup 0 3 6 8)
theorem t68770_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,3,8,0,7] [] [] t68770 = true := by
  decide +kernel
def t68769 : CertTree := (.conflictDup 0 3 5 7)
theorem t68769_ok : checkTreeNode 11 72 9 [2,4,5,0,1,8,3,0,0,7] [] [] t68769 = true := by
  decide +kernel
def t68768 : CertTree := (.conflictDup 1 3 3 5)
theorem t68768_ok : checkTreeNode 11 72 9 [2,4,5,8,1,0,3,0,0,7] [] [] t68768 = true := by
  decide +kernel
def t68767 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t68767_ok : checkTreeNode 11 72 9 [2,4,5,0,1,0,3,0,0,7] [8] [] t68767 = true := by
  decide +kernel
def t37125 : CertTree := (.advance 0 2 t68802)
theorem t37125_ok : checkTreeNode 11 72 8 [2,6,0,0,1,0,3,4,0,5] [] [] t37125 = true := by
  dsimp only [t37125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68802_ok]
  decide +kernel
def t37124 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37124_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,3,7,6,5] [] [] t37124 = true := by
  decide +kernel
def t37123 : CertTree := (.conflictDup 4 7 8 10)
theorem t37123_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,3,0,6,5] [] [] t37123 = true := by
  decide +kernel
def t37122 : CertTree := (.conflictDup 2 4 8 10)
theorem t37122_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,3,0,6,5] [] [] t37122 = true := by
  decide +kernel
def t37121 : CertTree := (.conflictDup 1 3 8 10)
theorem t37121_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,3,0,6,5] [] [] t37121 = true := by
  decide +kernel
def t37120 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37120_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,3,0,6,5] [7] [] t37120 = true := by
  decide +kernel
def t37119 : CertTree := (.conflictDup 0 3 8 10)
theorem t37119_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,3,0,7,5] [] [] t37119 = true := by
  decide +kernel
def t37118 : CertTree := (.conflictDup 1 3 6 8)
theorem t37118_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,3,7,0,5] [] [] t37118 = true := by
  decide +kernel
def t37117 : CertTree := (.conflictDup 1 3 5 7)
theorem t37117_ok : checkTreeNode 11 72 8 [2,6,4,0,1,7,3,0,0,5] [] [] t37117 = true := by
  decide +kernel
def t37116 : CertTree := (.conflictDup 0 2 3 5)
theorem t37116_ok : checkTreeNode 11 72 8 [2,6,4,7,1,0,3,0,0,5] [] [] t37116 = true := by
  decide +kernel
def t37115 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t37115_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,3,0,0,5] [7] [] t37115 = true := by
  decide +kernel
def t37114 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t37114_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,3,7,5,6] [] [] t37114 = true := by
  decide +kernel
def t37113 : CertTree := (.conflictDup 4 7 8 10)
theorem t37113_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,3,0,5,6] [] [] t37113 = true := by
  decide +kernel
def t37112 : CertTree := (.conflictDup 2 4 8 10)
theorem t37112_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,3,0,5,6] [] [] t37112 = true := by
  decide +kernel
def t37111 : CertTree := (.conflictDup 1 3 8 10)
theorem t37111_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,3,0,5,6] [] [] t37111 = true := by
  decide +kernel
def t37110 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37110_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,3,0,5,6] [7] [] t37110 = true := by
  decide +kernel
def t37109 : CertTree := (.conflictDup 0 3 8 10)
theorem t37109_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,3,0,5,7] [] [] t37109 = true := by
  decide +kernel
def t37108 : CertTree := (.conflictDup 0 3 7 9)
theorem t37108_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,3,7,5,0] [] [] t37108 = true := by
  decide +kernel
def t37107 : CertTree := (.conflictDup 1 3 5 7)
theorem t37107_ok : checkTreeNode 11 72 8 [2,6,4,0,1,7,3,0,5,0] [] [] t37107 = true := by
  decide +kernel
def t37106 : CertTree := (.conflictDup 0 2 3 5)
theorem t37106_ok : checkTreeNode 11 72 8 [2,6,4,7,1,0,3,0,5,0] [] [] t37106 = true := by
  decide +kernel
def t37105 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t37105_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,3,0,5,0] [7] [] t37105 = true := by
  decide +kernel
def t37104 : CertTree := (.branch false t68797 [(3,t68798),(5,t68799),(7,t68800),(8,t68801)])
theorem t37104_ok : checkTreeNode 11 72 8 [2,5,4,0,1,0,3,0,0,6] [] [] t37104 = true := by
  dsimp only [t37104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68797_ok,t68798_ok,t68799_ok,t68800_ok,t68801_ok]
  decide +kernel
def t37103 : CertTree := (.branch false t68792 [(2,t68793),(3,t68794),(5,t68795),(7,t68796)])
theorem t37103_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,3,0,7,5] [] [] t37103 = true := by
  dsimp only [t37103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68792_ok,t68793_ok,t68794_ok,t68795_ok,t68796_ok]
  decide +kernel
def t37102 : CertTree := (.branch false t68787 [(2,t68788),(3,t68789),(5,t68790),(8,t68791)])
theorem t37102_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,3,7,0,5] [] [] t37102 = true := by
  dsimp only [t37102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68787_ok,t68788_ok,t68789_ok,t68790_ok,t68791_ok]
  decide +kernel
def t37101 : CertTree := (.dual 9998 [(526,p 0xaaa520e29061482913c618830c2),(1053,p 0x2a990838b1c318818c2),(1579,p 0x4a52)] [])
theorem t37101_ok : checkTreeNode 11 72 8 [2,4,0,0,1,7,3,0,0,5] [] [] t37101 = true := by
  decide +kernel
def t37100 : CertTree := (.dual 9999 [(370,p 0xaaa520e4c931441882c518828c2),(741,p 0xaaa520e44831439882c518828c2),(2593,p 0x4a52)] [])
theorem t37100_ok : checkTreeNode 11 72 8 [2,4,0,7,1,0,3,0,0,5] [] [] t37100 = true := by
  decide +kernel
def t37099 : CertTree := (.branch false t68782 [(3,t68783),(5,t68784),(7,t68785),(8,t68786)])
theorem t37099_ok : checkTreeNode 11 72 8 [2,4,7,0,1,0,3,0,0,5] [] [] t37099 = true := by
  dsimp only [t37099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68782_ok,t68783_ok,t68784_ok,t68785_ok,t68786_ok]
  decide +kernel
def t37098 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t37098_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,3,0,0,5] [7] [] t37098 = true := by
  decide +kernel
def t37097 : CertTree := (.branch false t68777 [(2,t68778),(3,t68779),(5,t68780),(7,t68781)])
theorem t37097_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,3,0,5,7] [] [] t37097 = true := by
  dsimp only [t37097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68777_ok,t68778_ok,t68779_ok,t68780_ok,t68781_ok]
  decide +kernel
def t37096 : CertTree := (.dual 10001 [(714,p 0x15294914a40a51c992628f2c518828c2),(715,p 0x15294914a40a51c78e628b2c318818c2)] [])
theorem t37096_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,3,7,5,0] [] [] t37096 = true := by
  decide +kernel
def t37095 : CertTree := (.dual 10000 [(909,p 0x1529492a520e250612828f34518828c2),(303,p 0x15294926420e1c318818c2),(5758,p 0x5294)] [])
theorem t37095_ok : checkTreeNode 11 72 8 [2,4,0,0,1,7,3,0,5,0] [] [] t37095 = true := by
  decide +kernel
def t37094 : CertTree := (.dual 10000 [(889,p 0x1529492a520e4c931439882c518828c2),(222,p 0x1529492a4a0e3c731431882c518828c2),(5778,p 0x5294)] [])
theorem t37094_ok : checkTreeNode 11 72 8 [2,4,0,7,1,0,3,0,5,0] [] [] t37094 = true := by
  decide +kernel
def t37093 : CertTree := (.branch false t68772 [(3,t68773),(5,t68774),(7,t68775),(9,t68776)])
theorem t37093_ok : checkTreeNode 11 72 8 [2,4,7,0,1,0,3,0,5,0] [] [] t37093 = true := by
  dsimp only [t37093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68772_ok,t68773_ok,t68774_ok,t68775_ok,t68776_ok]
  decide +kernel
def t37092 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t37092_ok : checkTreeNode 11 72 8 [2,4,0,0,1,0,3,0,5,0] [7] [] t37092 = true := by
  decide +kernel
def t37091 : CertTree := (.branch false t68767 [(3,t68768),(5,t68769),(7,t68770),(8,t68771)])
theorem t37091_ok : checkTreeNode 11 72 8 [2,4,5,0,1,0,3,0,0,7] [] [] t37091 = true := by
  dsimp only [t37091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68767_ok,t68768_ok,t68769_ok,t68770_ok,t68771_ok]
  decide +kernel
def t37090 : CertTree := (.dual 11 [(1,p 0x1529492a520e44831468a41852082902),(1,p 0x15294926420e3c73142908)] [])
theorem t37090_ok : checkTreeNode 11 72 8 [2,4,5,0,1,0,3,0,7,0] [] [] t37090 = true := by
  decide +kernel
def t37089 : CertTree := (.dual 9997 [(247,p 0x1554a4a0524e4c831468a41852082902),(185,p 0x1554a4a0524e4c831458a41852082902),(617,p 0x1554a4a0524e4c831458a41842082102),(247,p 0x1554a4a0524e44831458a41842082102),(185,p 0x1554a4a0524e44731458a41842082102),(62,p 0x2a4a52)] [])
theorem t37089_ok : checkTreeNode 11 72 8 [2,4,5,0,1,0,3,7,0,0] [] [] t37089 = true := by
  decide +kernel
def t37088 : CertTree := (.conflictDup 0 3 4 7)
theorem t37088_ok : checkTreeNode 11 72 8 [2,4,5,0,1,7,3,0,0,0] [] [] t37088 = true := by
  decide +kernel
def t37087 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873103186),(2,p 0x2aaaa520e4473143188),(2,p 0x55529081e318a),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t37087_ok : checkTreeNode 11 72 8 [2,4,5,7,1,0,3,0,0,0] [] [] t37087 = true := by
  decide +kernel
def t37086 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t37086_ok : checkTreeNode 11 72 8 [2,4,5,0,1,0,3,0,0,0] [7] [] t37086 = true := by
  decide +kernel
def t17326 : CertTree := (.dual 25 [(1,p 0x1120c51a58e1882),(2,p 0xf1cc51658e1882),(1,p 0xf1cc51658e1082),(2,p 0xf18c51638e1082),(2,p 0x1638a1082)] [])
theorem t17326_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,3,4,6,5] [] [] t17326 = true := by
  decide +kernel
def t17325 : CertTree := (.conflictDup 4 6 6 8)
theorem t17325_ok : checkTreeNode 11 72 7 [2,0,0,0,1,6,3,4,0,5] [] [] t17325 = true := by
  decide +kernel
def t17324 : CertTree := (.conflictDup 3 5 6 8)
theorem t17324_ok : checkTreeNode 11 72 7 [2,0,0,6,1,0,3,4,0,5] [] [] t17324 = true := by
  decide +kernel
def t17323 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t17323_ok : checkTreeNode 11 72 7 [2,0,6,0,1,0,3,4,0,5] [] [] t17323 = true := by
  decide +kernel
def t17322 : CertTree := (.advance 6 8 t37125)
theorem t17322_ok : checkTreeNode 11 72 7 [2,6,0,0,1,0,3,4,0,5] [] [] t17322 = true := by
  dsimp only [t17322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37125_ok]
  decide +kernel
def t17321 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17321_ok : checkTreeNode 11 72 7 [2,0,0,0,1,0,3,4,0,5] [6] [] t17321 = true := by
  decide +kernel
def t17320 : CertTree := (.branch false t37120 [(1,t37121),(3,t37122),(5,t37123),(7,t37124)])
theorem t17320_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,3,0,6,5] [] [] t17320 = true := by
  dsimp only [t17320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37120_ok,t37121_ok,t37122_ok,t37123_ok,t37124_ok]
  decide +kernel
def t17319 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t17319_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,3,6,0,5] [] [] t17319 = true := by
  decide +kernel
def t17318 : CertTree := (.dual 9997 [(476,p 0xaaa520e29061482911c831e3082),(476,p 0xaaa4a0e210610828d14830e1882),(477,p 0x1521080e1082)] [])
theorem t17318_ok : checkTreeNode 11 72 7 [2,0,4,0,1,6,3,0,0,5] [] [] t17318 = true := by
  decide +kernel
def t17317 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t17317_ok : checkTreeNode 11 72 7 [2,0,4,6,1,0,3,0,0,5] [] [] t17317 = true := by
  decide +kernel
def t17316 : CertTree := (.branch false t37115 [(3,t37116),(5,t37117),(7,t37118),(8,t37119)])
theorem t17316_ok : checkTreeNode 11 72 7 [2,6,4,0,1,0,3,0,0,5] [] [] t17316 = true := by
  dsimp only [t17316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37115_ok,t37116_ok,t37117_ok,t37118_ok,t37119_ok]
  decide +kernel
def t17315 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17315_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,3,0,0,5] [6] [] t17315 = true := by
  decide +kernel
def t17314 : CertTree := (.branch false t37110 [(1,t37111),(3,t37112),(5,t37113),(7,t37114)])
theorem t17314_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,3,0,5,6] [] [] t17314 = true := by
  dsimp only [t17314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37110_ok,t37111_ok,t37112_ok,t37113_ok,t37114_ok]
  decide +kernel
def t17313 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17313_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,3,6,5,0] [] [] t17313 = true := by
  decide +kernel
def t17312 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t17312_ok : checkTreeNode 11 72 7 [2,0,4,0,1,6,3,0,5,0] [] [] t17312 = true := by
  decide +kernel
def t17311 : CertTree := (.dual 9998 [(357,p 0x1529492a520e549314498818c3162882),(714,p 0xa94a495290722398a1cc4162882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t17311_ok : checkTreeNode 11 72 7 [2,0,4,6,1,0,3,0,5,0] [] [] t17311 = true := by
  decide +kernel
def t17310 : CertTree := (.branch false t37105 [(3,t37106),(5,t37107),(7,t37108),(9,t37109)])
theorem t17310_ok : checkTreeNode 11 72 7 [2,6,4,0,1,0,3,0,5,0] [] [] t17310 = true := by
  dsimp only [t17310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37105_ok,t37106_ok,t37107_ok,t37108_ok,t37109_ok]
  decide +kernel
def t17309 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t17309_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,3,0,5,0] [6] [] t17309 = true := by
  decide +kernel
def t17308 : CertTree := (.advance 0 2 t37104)
theorem t17308_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,3,0,0,6] [] [] t17308 = true := by
  dsimp only [t17308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37104_ok]
  decide +kernel
def t17307 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906),(2,p 0x5294)] [])
theorem t17307_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,3,0,6,0] [] [] t17307 = true := by
  decide +kernel
def t17306 : CertTree := (.conflictDup 1 3 6 8)
theorem t17306_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,3,6,0,0] [] [] t17306 = true := by
  decide +kernel
def t17305 : CertTree := (.conflictDup 1 3 5 7)
theorem t17305_ok : checkTreeNode 11 72 7 [2,5,4,0,1,6,3,0,0,0] [] [] t17305 = true := by
  decide +kernel
def t17304 : CertTree := (.conflictDup 0 2 3 5)
theorem t17304_ok : checkTreeNode 11 72 7 [2,5,4,6,1,0,3,0,0,0] [] [] t17304 = true := by
  decide +kernel
def t17303 : CertTree := (.dual 30 [(1,p 0x2aaaa520e54831478c41852082902),(2,p 0x2aaaa520e44731468a41842082102),(2,p 0xaaa52103c63142908),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t17303_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,3,0,0,0] [6] [] t17303 = true := by
  decide +kernel
def t17302 : CertTree := (.branch false t37098 [(2,t37099),(3,t37100),(5,t37101),(7,t37102),(8,t37103)])
theorem t17302_ok : checkTreeNode 11 72 7 [2,4,0,0,1,0,3,0,0,5] [] [] t17302 = true := by
  dsimp only [t17302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37098_ok,t37099_ok,t37100_ok,t37101_ok,t37102_ok,t37103_ok]
  decide +kernel
def t17301 : CertTree := (.branch false t37092 [(2,t37093),(3,t37094),(5,t37095),(7,t37096),(9,t37097)])
theorem t17301_ok : checkTreeNode 11 72 7 [2,4,0,0,1,0,3,0,5,0] [] [] t17301 = true := by
  dsimp only [t17301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37092_ok,t37093_ok,t37094_ok,t37095_ok,t37096_ok,t37097_ok]
  decide +kernel
def t17300 : CertTree := (.branch false t37086 [(3,t37087),(5,t37088),(7,t37089),(8,t37090),(9,t37091)])
theorem t17300_ok : checkTreeNode 11 72 7 [2,4,5,0,1,0,3,0,0,0] [] [] t17300 = true := by
  dsimp only [t17300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37086_ok,t37087_ok,t37088_ok,t37089_ok,t37090_ok,t37091_ok]
  decide +kernel
def t6130 : CertTree := (.branch false t17321 [(1,t17322),(2,t17323),(3,t17324),(5,t17325),(8,t17326)])
theorem t6130_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,3,4,0,5] [] [] t6130 = true := by
  dsimp only [t6130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17321_ok,t17322_ok,t17323_ok,t17324_ok,t17325_ok,t17326_ok]
  decide +kernel
def t6129 : CertTree := (.dual 10001 [(259,p 0x2a5292294814a39120c51a5922082),(689,p 0x2a5292294814a39120c51a58e1882),(259,p 0x2a5292294814a3911cc51a58e1882),(603,p 0x15294914a40f18c51638e1882),(1121,p 0x2a529229481638a1082)] [])
theorem t6129_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,3,4,5,0] [] [] t6129 = true := by
  decide +kernel
def t6128 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e29261e6962882),(2,p 0xaaa525029271a5922082),(2,p 0x55529281638e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t6128_ok : checkTreeNode 11 72 6 [2,0,0,0,1,5,3,4,0,0] [] [] t6128 = true := by
  decide +kernel
def t6127 : CertTree := (.dual 9998 [(816,p 0x2aa94940a49c99062883106962882),(102,p 0x2aa94940a49c88e62873105962882),(102,p 0x1554a4a068c62863105962882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t6127_ok : checkTreeNode 11 72 6 [2,0,0,5,1,0,3,4,0,0] [] [] t6127 = true := by
  decide +kernel
def t6126 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6126_ok : checkTreeNode 11 72 6 [2,0,5,0,1,0,3,4,0,0] [] [] t6126 = true := by
  decide +kernel
def t6125 : CertTree := (.conflictDup 0 2 6 8)
theorem t6125_ok : checkTreeNode 11 72 6 [2,5,0,0,1,0,3,4,0,0] [] [] t6125 = true := by
  decide +kernel
def t6124 : CertTree := (.dual 30 [(1,p 0x555292814939520c51e6962882),(2,p 0x55529281493911cc51a5922082),(2,p 0x2aa94940f18c51638e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t6124_ok : checkTreeNode 11 72 6 [2,0,0,0,1,0,3,4,0,0] [5] [] t6124 = true := by
  decide +kernel
def t6123 : CertTree := (.branch false t17315 [(1,t17316),(3,t17317),(5,t17318),(7,t17319),(8,t17320)])
theorem t6123_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,3,0,0,5] [] [] t6123 = true := by
  dsimp only [t6123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17315_ok,t17316_ok,t17317_ok,t17318_ok,t17319_ok,t17320_ok]
  decide +kernel
def t6122 : CertTree := (.branch false t17309 [(1,t17310),(3,t17311),(5,t17312),(7,t17313),(9,t17314)])
theorem t6122_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,3,0,5,0] [] [] t6122 = true := by
  dsimp only [t6122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17309_ok,t17310_ok,t17311_ok,t17312_ok,t17313_ok,t17314_ok]
  decide +kernel
def t6121 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6121_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,3,5,0,0] [] [] t6121 = true := by
  decide +kernel
def t6120 : CertTree := (.dual 9998 [(714,p 0x2aaaa520e290614828f1c831a3082),(1429,p 0x55321080a1082)] [])
theorem t6120_ok : checkTreeNode 11 72 6 [2,0,4,0,1,5,3,0,0,0] [] [] t6120 = true := by
  decide +kernel
def t6119 : CertTree := (.dual 50 [(2,p 0x2aaaa520e549314498818c31a2882),(1,p 0x2aaaa520e447314398818c3162882),(2,p 0x1555529071e398a1cc4162882),(3,p 0x155484201084),(2,p 0x154c84201084),(3,p 0x5494a41084),(17,p 0x5294)] [])
theorem t6119_ok : checkTreeNode 11 72 6 [2,0,4,5,1,0,3,0,0,0] [] [] t6119 = true := by
  decide +kernel
def t6118 : CertTree := (.branch false t17303 [(3,t17304),(5,t17305),(7,t17306),(8,t17307),(9,t17308)])
theorem t6118_ok : checkTreeNode 11 72 6 [2,5,4,0,1,0,3,0,0,0] [] [] t6118 = true := by
  dsimp only [t6118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17303_ok,t17304_ok,t17305_ok,t17306_ok,t17307_ok,t17308_ok]
  decide +kernel
def t6117 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t6117_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,3,0,0,0] [5] [] t6117 = true := by
  decide +kernel
def t6116 : CertTree := (.advance 0 2 t17302)
theorem t6116_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,3,0,0,5] [] [] t6116 = true := by
  dsimp only [t6116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17302_ok]
  decide +kernel
def t6115 : CertTree := (.advance 0 2 t17301)
theorem t6115_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,3,0,5,0] [] [] t6115 = true := by
  dsimp only [t6115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17301_ok]
  decide +kernel
def t6114 : CertTree := (.dual 10000 [(667,p 0x2aa94940a49c992628f2c518828c2),(333,p 0x2aa94940a49c890628b2c518828c2),(333,p 0x2aa94940949c78e628b1c318818c2),(1000,p 0x2a4a52),(4000,p 0x5294)] [])
theorem t6114_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,3,5,0,0] [] [] t6114 = true := by
  decide +kernel
def t6113 : CertTree := (.conflictDup 0 2 4 6)
theorem t6113_ok : checkTreeNode 11 72 6 [2,4,0,0,1,5,3,0,0,0] [] [] t6113 = true := by
  decide +kernel
def t6112 : CertTree := (.conflictDup 0 2 3 5)
theorem t6112_ok : checkTreeNode 11 72 6 [2,4,0,5,1,0,3,0,0,0] [] [] t6112 = true := by
  decide +kernel
def t6111 : CertTree := (.advance 0 2 t17300)
theorem t6111_ok : checkTreeNode 11 72 6 [2,4,5,0,1,0,3,0,0,0] [] [] t6111 = true := by
  dsimp only [t6111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17300_ok]
  decide +kernel
def t6110 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t6110_ok : checkTreeNode 11 72 6 [2,4,0,0,1,0,3,0,0,0] [5] [] t6110 = true := by
  decide +kernel
def t1706 : CertTree := (.branch false t6124 [(1,t6125),(2,t6126),(3,t6127),(5,t6128),(8,t6129),(9,t6130)])
theorem t1706_ok : checkTreeNode 11 72 5 [2,0,0,0,1,0,3,4,0,0] [] [] t1706 = true := by
  dsimp only [t1706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6124_ok,t6125_ok,t6126_ok,t6127_ok,t6128_ok,t6129_ok,t6130_ok]
  decide +kernel
def t1705 : CertTree := (.dual 10000 [(476,p 0x55554a41c520c29051e79a3082),(238,p 0x55554a41c4a0c25051e68e1882),(238,p 0x5554c941c420c21051a48e1882),(477,p 0x55521081238e1882),(238,p 0x2a525210840a1082),(476,p 0x1529290a1082),(3333,p 0x5294)] [])
theorem t1705_ok : checkTreeNode 11 72 5 [2,0,0,0,1,4,3,0,0,0] [] [] t1705 = true := by
  decide +kernel
def t1704 : CertTree := (.dual 10003 [(526,p 0x55554a41c99062883106962882),(527,p 0x55554a41c89062873105962882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t1704_ok : checkTreeNode 11 72 5 [2,0,0,4,1,0,3,0,0,0] [] [] t1704 = true := by
  decide +kernel
def t1703 : CertTree := (.branch false t6117 [(1,t6118),(3,t6119),(5,t6120),(7,t6121),(8,t6122),(9,t6123)])
theorem t1703_ok : checkTreeNode 11 72 5 [2,0,4,0,1,0,3,0,0,0] [] [] t1703 = true := by
  dsimp only [t1703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6117_ok,t6118_ok,t6119_ok,t6120_ok,t6121_ok,t6122_ok,t6123_ok]
  decide +kernel
def t1702 : CertTree := (.branch false t6110 [(2,t6111),(3,t6112),(5,t6113),(7,t6114),(8,t6115),(9,t6116)])
theorem t1702_ok : checkTreeNode 11 72 5 [2,4,0,0,1,0,3,0,0,0] [] [] t1702 = true := by
  dsimp only [t1702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6110_ok,t6111_ok,t6112_ok,t6113_ok,t6114_ok,t6115_ok,t6116_ok]
  decide +kernel
end Pure11L72
