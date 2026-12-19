import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225979 : CertTree := (.conflictDup 2 4 7 10)
theorem t225979_ok : checkTreeNode 11 72 16 [1,8,15,2,3,11,12,7,6,4] [] [] t225979 = true := by
  decide +kernel
def t225978 : CertTree := (.dual 11 [(1,p 0x3c518828c2)] [])
theorem t225978_ok : checkTreeNode 11 72 16 [1,8,0,2,3,11,12,7,6,4] [15] [] t225978 = true := by
  decide +kernel
def t225977 : CertTree := (.conflictDup 2 4 7 9)
theorem t225977_ok : checkTreeNode 11 72 16 [1,7,15,2,3,9,13,11,6,4] [] [] t225977 = true := by
  decide +kernel
def t225976 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225976_ok : checkTreeNode 11 72 16 [1,7,0,2,3,9,13,11,6,4] [15] [] t225976 = true := by
  decide +kernel
def t220581 : CertTree := (.branch false t225978 [(2,t225979)])
theorem t220581_ok : checkTreeNode 11 72 15 [1,8,0,2,3,11,12,7,6,4] [] [] t220581 = true := by
  dsimp only [t220581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225978_ok,t225979_ok]
  decide +kernel
def t220580 : CertTree := (.branch false t225976 [(2,t225977)])
theorem t220580_ok : checkTreeNode 11 72 15 [1,7,0,2,3,9,13,11,6,4] [] [] t220580 = true := by
  dsimp only [t220580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225976_ok,t225977_ok]
  decide +kernel
def t208446 : CertTree := (.conflictDup 4 6 7 10)
theorem t208446_ok : checkTreeNode 11 72 14 [1,4,0,2,6,13,11,9,3,7] [] [] t208446 = true := by
  decide +kernel
def t208445 : CertTree := (.conflictDup 1 4 7 10)
theorem t208445_ok : checkTreeNode 11 72 14 [1,4,13,2,6,0,11,9,3,7] [] [] t208445 = true := by
  decide +kernel
def t208444 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t208444_ok : checkTreeNode 11 72 14 [1,4,0,2,6,0,11,9,3,7] [13] [] t208444 = true := by
  decide +kernel
def t208443 : CertTree := (.conflictDup 2 4 7 9)
theorem t208443_ok : checkTreeNode 11 72 14 [1,4,13,2,6,11,9,12,3,7] [] [] t208443 = true := by
  decide +kernel
def t208442 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208442_ok : checkTreeNode 11 72 14 [1,4,0,2,6,11,9,12,3,7] [13] [] t208442 = true := by
  decide +kernel
def t208310 : CertTree := (.advance 4 6 t220581)
theorem t208310_ok : checkTreeNode 11 72 14 [1,8,0,2,3,11,12,7,6,4] [] [] t208310 = true := by
  dsimp only [t208310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220581_ok]
  decide +kernel
def t208309 : CertTree := (.conflictDup 2 4 7 9)
theorem t208309_ok : checkTreeNode 11 72 14 [1,7,13,2,3,11,12,9,6,4] [] [] t208309 = true := by
  decide +kernel
def t208308 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t208308_ok : checkTreeNode 11 72 14 [1,7,0,2,3,11,12,9,6,4] [13] [] t208308 = true := by
  decide +kernel
def t208307 : CertTree := (.conflictDup 1 4 7 10)
theorem t208307_ok : checkTreeNode 11 72 14 [1,7,13,2,3,11,9,12,6,4] [] [] t208307 = true := by
  decide +kernel
def t208306 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t208306_ok : checkTreeNode 11 72 14 [1,7,0,2,3,11,9,12,6,4] [13] [] t208306 = true := by
  decide +kernel
def t208305 : CertTree := (.advance 3 6 t220580)
theorem t208305_ok : checkTreeNode 11 72 14 [1,7,0,2,3,9,13,11,6,4] [] [] t208305 = true := by
  dsimp only [t208305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220580_ok]
  decide +kernel
def t208304 : CertTree := (.conflictDup 0 3 7 10)
theorem t208304_ok : checkTreeNode 11 72 14 [1,7,13,2,3,9,0,11,6,4] [] [] t208304 = true := by
  decide +kernel
def t208303 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t208303_ok : checkTreeNode 11 72 14 [1,7,0,2,3,9,0,11,6,4] [13] [] t208303 = true := by
  decide +kernel
def t208302 : CertTree := (.conflictDup 4 7 7 10)
theorem t208302_ok : checkTreeNode 11 72 14 [1,7,0,2,3,9,11,13,6,4] [] [] t208302 = true := by
  decide +kernel
def t208301 : CertTree := (.conflictDup 1 3 5 7)
theorem t208301_ok : checkTreeNode 11 72 14 [1,7,13,2,3,9,11,0,6,4] [] [] t208301 = true := by
  decide +kernel
def t208300 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208300_ok : checkTreeNode 11 72 14 [1,7,0,2,3,9,11,0,6,4] [13] [] t208300 = true := by
  decide +kernel
def t185365 : CertTree := (.branch false t208444 [(2,t208445),(5,t208446)])
theorem t185365_ok : checkTreeNode 11 72 13 [1,4,0,2,6,0,11,9,3,7] [] [] t185365 = true := by
  dsimp only [t185365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208444_ok,t208445_ok,t208446_ok]
  decide +kernel
def t185364 : CertTree := (.conflictDup 5 7 7 10)
theorem t185364_ok : checkTreeNode 11 72 13 [1,4,0,2,6,12,9,11,3,7] [] [] t185364 = true := by
  decide +kernel
def t185363 : CertTree := (.conflictDup 2 4 7 9)
theorem t185363_ok : checkTreeNode 11 72 13 [1,4,12,2,6,0,9,11,3,7] [] [] t185363 = true := by
  decide +kernel
def t185362 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185362_ok : checkTreeNode 11 72 13 [1,4,0,2,6,0,9,11,3,7] [12] [] t185362 = true := by
  decide +kernel
def t185361 : CertTree := (.branch false t208442 [(2,t208443)])
theorem t185361_ok : checkTreeNode 11 72 13 [1,4,0,2,6,11,9,12,3,7] [] [] t185361 = true := by
  dsimp only [t185361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208442_ok,t208443_ok]
  decide +kernel
def t185360 : CertTree := (.conflictDup 2 5 5 7)
theorem t185360_ok : checkTreeNode 11 72 13 [1,4,12,2,6,11,9,0,3,7] [] [] t185360 = true := by
  decide +kernel
def t185359 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185359_ok : checkTreeNode 11 72 13 [1,4,0,2,6,11,9,0,3,7] [12] [] t185359 = true := by
  decide +kernel
def t185358 : CertTree := (.conflictDup 5 7 7 10)
theorem t185358_ok : checkTreeNode 11 72 13 [1,4,0,2,6,9,12,11,3,7] [] [] t185358 = true := by
  decide +kernel
def t185357 : CertTree := (.conflictDup 2 4 7 9)
theorem t185357_ok : checkTreeNode 11 72 13 [1,4,12,2,6,9,0,11,3,7] [] [] t185357 = true := by
  decide +kernel
def t185356 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t185356_ok : checkTreeNode 11 72 13 [1,4,0,2,6,9,0,11,3,7] [12] [] t185356 = true := by
  decide +kernel
def t185355 : CertTree := (.conflictDup 4 6 7 9)
theorem t185355_ok : checkTreeNode 11 72 13 [1,4,0,2,6,9,11,12,3,7] [] [] t185355 = true := by
  decide +kernel
def t185354 : CertTree := (.conflictDup 2 5 5 7)
theorem t185354_ok : checkTreeNode 11 72 13 [1,4,12,2,6,9,11,0,3,7] [] [] t185354 = true := by
  decide +kernel
def t185353 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185353_ok : checkTreeNode 11 72 13 [1,4,0,2,6,9,11,0,3,7] [12] [] t185353 = true := by
  decide +kernel
def t185167 : CertTree := (.conflictDup 3 6 7 10)
theorem t185167_ok : checkTreeNode 11 72 13 [1,8,0,2,3,12,11,7,6,4] [] [] t185167 = true := by
  decide +kernel
def t185166 : CertTree := (.conflictDup 2 5 7 10)
theorem t185166_ok : checkTreeNode 11 72 13 [1,8,12,2,3,0,11,7,6,4] [] [] t185166 = true := by
  decide +kernel
def t185165 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185165_ok : checkTreeNode 11 72 13 [1,8,0,2,3,0,11,7,6,4] [12] [] t185165 = true := by
  decide +kernel
def t185164 : CertTree := (.advance 7 9 t208310)
theorem t185164_ok : checkTreeNode 11 72 13 [1,8,0,2,3,11,12,7,6,4] [] [] t185164 = true := by
  dsimp only [t185164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208310_ok]
  decide +kernel
def t185163 : CertTree := (.conflictDup 2 5 7 10)
theorem t185163_ok : checkTreeNode 11 72 13 [1,8,12,2,3,11,0,7,6,4] [] [] t185163 = true := by
  decide +kernel
def t185162 : CertTree := (.dual 4 [(1,p 0x1ce71220c4),(3,p 0x39ce)] [])
theorem t185162_ok : checkTreeNode 11 72 13 [1,8,0,2,3,11,0,7,6,4] [12] [] t185162 = true := by
  decide +kernel
def t185161 : CertTree := (.conflictDup 3 6 7 9)
theorem t185161_ok : checkTreeNode 11 72 13 [1,8,0,2,3,12,7,11,6,4] [] [] t185161 = true := by
  decide +kernel
def t185160 : CertTree := (.conflictDup 0 3 7 10)
theorem t185160_ok : checkTreeNode 11 72 13 [1,8,12,2,3,0,7,11,6,4] [] [] t185160 = true := by
  decide +kernel
def t185159 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185159_ok : checkTreeNode 11 72 13 [1,8,0,2,3,0,7,11,6,4] [12] [] t185159 = true := by
  decide +kernel
def t185158 : CertTree := (.conflictDup 5 7 7 9)
theorem t185158_ok : checkTreeNode 11 72 13 [1,8,0,2,3,11,7,12,6,4] [] [] t185158 = true := by
  decide +kernel
def t185157 : CertTree := (.conflictDup 0 3 4 7)
theorem t185157_ok : checkTreeNode 11 72 13 [1,8,12,2,3,11,7,0,6,4] [] [] t185157 = true := by
  decide +kernel
def t185156 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t185156_ok : checkTreeNode 11 72 13 [1,8,0,2,3,11,7,0,6,4] [12] [] t185156 = true := by
  decide +kernel
def t185155 : CertTree := (.conflictDup 4 6 7 9)
theorem t185155_ok : checkTreeNode 11 72 13 [1,7,0,2,3,12,11,9,6,4] [] [] t185155 = true := by
  decide +kernel
def t185154 : CertTree := (.conflictDup 1 3 7 10)
theorem t185154_ok : checkTreeNode 11 72 13 [1,7,12,2,3,0,11,9,6,4] [] [] t185154 = true := by
  decide +kernel
def t185153 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185153_ok : checkTreeNode 11 72 13 [1,7,0,2,3,0,11,9,6,4] [12] [] t185153 = true := by
  decide +kernel
def t185152 : CertTree := (.branch false t208308 [(2,t208309)])
theorem t185152_ok : checkTreeNode 11 72 13 [1,7,0,2,3,11,12,9,6,4] [] [] t185152 = true := by
  dsimp only [t185152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208308_ok,t208309_ok]
  decide +kernel
def t185151 : CertTree := (.conflictDup 1 3 7 10)
theorem t185151_ok : checkTreeNode 11 72 13 [1,7,12,2,3,11,0,9,6,4] [] [] t185151 = true := by
  decide +kernel
def t185150 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t185150_ok : checkTreeNode 11 72 13 [1,7,0,2,3,11,0,9,6,4] [12] [] t185150 = true := by
  decide +kernel
def t185149 : CertTree := (.conflictDup 5 7 7 10)
theorem t185149_ok : checkTreeNode 11 72 13 [1,7,0,2,3,12,9,11,6,4] [] [] t185149 = true := by
  decide +kernel
def t185148 : CertTree := (.conflictDup 1 4 7 10)
theorem t185148_ok : checkTreeNode 11 72 13 [1,7,12,2,3,0,9,11,6,4] [] [] t185148 = true := by
  decide +kernel
def t185147 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185147_ok : checkTreeNode 11 72 13 [1,7,0,2,3,0,9,11,6,4] [12] [] t185147 = true := by
  decide +kernel
def t185146 : CertTree := (.branch false t208306 [(2,t208307)])
theorem t185146_ok : checkTreeNode 11 72 13 [1,7,0,2,3,11,9,12,6,4] [] [] t185146 = true := by
  dsimp only [t185146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208306_ok,t208307_ok]
  decide +kernel
def t185145 : CertTree := (.conflictDup 0 3 5 7)
theorem t185145_ok : checkTreeNode 11 72 13 [1,7,12,2,3,11,9,0,6,4] [] [] t185145 = true := by
  decide +kernel
def t185144 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t185144_ok : checkTreeNode 11 72 13 [1,7,0,2,3,11,9,0,6,4] [12] [] t185144 = true := by
  decide +kernel
def t185143 : CertTree := (.branch false t208303 [(2,t208304),(6,t208305)])
theorem t185143_ok : checkTreeNode 11 72 13 [1,7,0,2,3,9,0,11,6,4] [] [] t185143 = true := by
  dsimp only [t185143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208303_ok,t208304_ok,t208305_ok]
  decide +kernel
def t185142 : CertTree := (.branch false t208300 [(2,t208301),(7,t208302)])
theorem t185142_ok : checkTreeNode 11 72 13 [1,7,0,2,3,9,11,0,6,4] [] [] t185142 = true := by
  dsimp only [t185142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208300_ok,t208301_ok,t208302_ok]
  decide +kernel
def t185141 : CertTree := (.conflictDup 3 6 7 10)
theorem t185141_ok : checkTreeNode 11 72 13 [1,9,0,2,3,12,8,6,7,4] [] [] t185141 = true := by
  decide +kernel
def t185140 : CertTree := (.conflictDup 2 5 7 10)
theorem t185140_ok : checkTreeNode 11 72 13 [1,9,12,2,3,0,8,6,7,4] [] [] t185140 = true := by
  decide +kernel
def t185139 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185139_ok : checkTreeNode 11 72 13 [1,9,0,2,3,0,8,6,7,4] [12] [] t185139 = true := by
  decide +kernel
def t185138 : CertTree := (.conflictDup 3 6 7 10)
theorem t185138_ok : checkTreeNode 11 72 13 [1,8,0,2,3,12,10,6,7,4] [] [] t185138 = true := by
  decide +kernel
def t185137 : CertTree := (.conflictDup 2 5 7 10)
theorem t185137_ok : checkTreeNode 11 72 13 [1,8,12,2,3,0,10,6,7,4] [] [] t185137 = true := by
  decide +kernel
def t185136 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185136_ok : checkTreeNode 11 72 13 [1,8,0,2,3,0,10,6,7,4] [12] [] t185136 = true := by
  decide +kernel
def t153603 : CertTree := (.advance 7 9 t185365)
theorem t153603_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,11,9,3,7] [] [] t153603 = true := by
  dsimp only [t153603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185365_ok]
  decide +kernel
def t153602 : CertTree := (.conflictDup 3 6 7 10)
theorem t153602_ok : checkTreeNode 11 72 12 [1,4,0,2,6,11,0,9,3,7] [] [] t153602 = true := by
  decide +kernel
def t153601 : CertTree := (.conflictDup 2 5 7 10)
theorem t153601_ok : checkTreeNode 11 72 12 [1,4,11,2,6,0,0,9,3,7] [] [] t153601 = true := by
  decide +kernel
def t153600 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t153600_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,0,9,3,7] [11] [] t153600 = true := by
  decide +kernel
def t153599 : CertTree := (.branch false t185362 [(2,t185363),(5,t185364)])
theorem t153599_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,9,11,3,7] [] [] t153599 = true := by
  dsimp only [t153599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185362_ok,t185363_ok,t185364_ok]
  decide +kernel
def t153598 : CertTree := (.branch false t185359 [(2,t185360),(7,t185361)])
theorem t153598_ok : checkTreeNode 11 72 12 [1,4,0,2,6,11,9,0,3,7] [] [] t153598 = true := by
  dsimp only [t153598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185359_ok,t185360_ok,t185361_ok]
  decide +kernel
def t153597 : CertTree := (.dual 5 [(1,p 0x1525071e398a),(1,p 0x318c)] [])
theorem t153597_ok : checkTreeNode 11 72 12 [1,4,11,2,6,0,9,0,3,7] [] [] t153597 = true := by
  decide +kernel
def t153596 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t153596_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,9,0,3,7] [11] [] t153596 = true := by
  decide +kernel
def t153595 : CertTree := (.branch false t185356 [(2,t185357),(6,t185358)])
theorem t153595_ok : checkTreeNode 11 72 12 [1,4,0,2,6,9,0,11,3,7] [] [] t153595 = true := by
  dsimp only [t153595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185356_ok,t185357_ok,t185358_ok]
  decide +kernel
def t153594 : CertTree := (.branch false t185353 [(2,t185354),(7,t185355)])
theorem t153594_ok : checkTreeNode 11 72 12 [1,4,0,2,6,9,11,0,3,7] [] [] t153594 = true := by
  dsimp only [t153594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185353_ok,t185354_ok,t185355_ok]
  decide +kernel
def t153593 : CertTree := (.conflictDup 1 3 4 6)
theorem t153593_ok : checkTreeNode 11 72 12 [1,4,11,2,6,9,0,0,3,7] [] [] t153593 = true := by
  decide +kernel
def t153592 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t153592_ok : checkTreeNode 11 72 12 [1,4,0,2,6,9,0,0,3,7] [11] [] t153592 = true := by
  decide +kernel
def t153591 : CertTree := (.conflictDup 4 6 6 8)
theorem t153591_ok : checkTreeNode 11 72 12 [1,4,0,2,6,11,7,10,3,9] [] [] t153591 = true := by
  decide +kernel
def t153590 : CertTree := (.conflictDup 2 4 7 9)
theorem t153590_ok : checkTreeNode 11 72 12 [1,4,11,2,6,0,7,10,3,9] [] [] t153590 = true := by
  decide +kernel
def t153589 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153589_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,7,10,3,9] [11] [] t153589 = true := by
  decide +kernel
def t153588 : CertTree := (.conflictDup 4 7 7 10)
theorem t153588_ok : checkTreeNode 11 72 12 [1,4,0,2,6,10,7,11,3,9] [] [] t153588 = true := by
  decide +kernel
def t153587 : CertTree := (.conflictDup 1 4 5 7)
theorem t153587_ok : checkTreeNode 11 72 12 [1,4,11,2,6,10,7,0,3,9] [] [] t153587 = true := by
  decide +kernel
def t153586 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153586_ok : checkTreeNode 11 72 12 [1,4,0,2,6,10,7,0,3,9] [11] [] t153586 = true := by
  decide +kernel
def t153336 : CertTree := (.branch false t185165 [(2,t185166),(5,t185167)])
theorem t153336_ok : checkTreeNode 11 72 12 [1,8,0,2,3,0,11,7,6,4] [] [] t153336 = true := by
  dsimp only [t153336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185165_ok,t185166_ok,t185167_ok]
  decide +kernel
def t153335 : CertTree := (.branch false t185162 [(2,t185163),(6,t185164)])
theorem t153335_ok : checkTreeNode 11 72 12 [1,8,0,2,3,11,0,7,6,4] [] [] t153335 = true := by
  dsimp only [t153335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185162_ok,t185163_ok,t185164_ok]
  decide +kernel
def t153334 : CertTree := (.conflictDup 2 4 7 9)
theorem t153334_ok : checkTreeNode 11 72 12 [1,8,11,2,3,0,0,7,6,4] [] [] t153334 = true := by
  decide +kernel
def t153333 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t153333_ok : checkTreeNode 11 72 12 [1,8,0,2,3,0,0,7,6,4] [11] [] t153333 = true := by
  decide +kernel
def t153332 : CertTree := (.branch false t185159 [(2,t185160),(5,t185161)])
theorem t153332_ok : checkTreeNode 11 72 12 [1,8,0,2,3,0,7,11,6,4] [] [] t153332 = true := by
  dsimp only [t153332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185159_ok,t185160_ok,t185161_ok]
  decide +kernel
def t153331 : CertTree := (.branch false t185156 [(2,t185157),(7,t185158)])
theorem t153331_ok : checkTreeNode 11 72 12 [1,8,0,2,3,11,7,0,6,4] [] [] t153331 = true := by
  dsimp only [t153331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185156_ok,t185157_ok,t185158_ok]
  decide +kernel
def t153330 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t153330_ok : checkTreeNode 11 72 12 [1,8,11,2,3,0,7,0,6,4] [] [] t153330 = true := by
  decide +kernel
def t153329 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t153329_ok : checkTreeNode 11 72 12 [1,8,0,2,3,0,7,0,6,4] [11] [] t153329 = true := by
  decide +kernel
def t153328 : CertTree := (.branch false t185153 [(2,t185154),(5,t185155)])
theorem t153328_ok : checkTreeNode 11 72 12 [1,7,0,2,3,0,11,9,6,4] [] [] t153328 = true := by
  dsimp only [t153328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185153_ok,t185154_ok,t185155_ok]
  decide +kernel
def t153327 : CertTree := (.branch false t185150 [(2,t185151),(6,t185152)])
theorem t153327_ok : checkTreeNode 11 72 12 [1,7,0,2,3,11,0,9,6,4] [] [] t153327 = true := by
  dsimp only [t153327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185150_ok,t185151_ok,t185152_ok]
  decide +kernel
def t153326 : CertTree := (.conflictDup 0 3 7 10)
theorem t153326_ok : checkTreeNode 11 72 12 [1,7,11,2,3,0,0,9,6,4] [] [] t153326 = true := by
  decide +kernel
def t153325 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t153325_ok : checkTreeNode 11 72 12 [1,7,0,2,3,0,0,9,6,4] [11] [] t153325 = true := by
  decide +kernel
def t153324 : CertTree := (.branch false t185147 [(2,t185148),(5,t185149)])
theorem t153324_ok : checkTreeNode 11 72 12 [1,7,0,2,3,0,9,11,6,4] [] [] t153324 = true := by
  dsimp only [t153324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185147_ok,t185148_ok,t185149_ok]
  decide +kernel
def t153323 : CertTree := (.branch false t185144 [(2,t185145),(7,t185146)])
theorem t153323_ok : checkTreeNode 11 72 12 [1,7,0,2,3,11,9,0,6,4] [] [] t153323 = true := by
  dsimp only [t153323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185144_ok,t185145_ok,t185146_ok]
  decide +kernel
def t153322 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t153322_ok : checkTreeNode 11 72 12 [1,7,11,2,3,0,9,0,6,4] [] [] t153322 = true := by
  decide +kernel
def t153321 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t153321_ok : checkTreeNode 11 72 12 [1,7,0,2,3,0,9,0,6,4] [11] [] t153321 = true := by
  decide +kernel
def t153320 : CertTree := (.advance 4 6 t185143)
theorem t153320_ok : checkTreeNode 11 72 12 [1,7,0,2,3,9,0,11,6,4] [] [] t153320 = true := by
  dsimp only [t153320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185143_ok]
  decide +kernel
def t153319 : CertTree := (.advance 4 6 t185142)
theorem t153319_ok : checkTreeNode 11 72 12 [1,7,0,2,3,9,11,0,6,4] [] [] t153319 = true := by
  dsimp only [t153319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185142_ok]
  decide +kernel
def t153318 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t153318_ok : checkTreeNode 11 72 12 [1,7,11,2,3,9,0,0,6,4] [] [] t153318 = true := by
  decide +kernel
def t153317 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t153317_ok : checkTreeNode 11 72 12 [1,7,0,2,3,9,0,0,6,4] [11] [] t153317 = true := by
  decide +kernel
def t153316 : CertTree := (.branch false t185139 [(2,t185140),(5,t185141)])
theorem t153316_ok : checkTreeNode 11 72 12 [1,9,0,2,3,0,8,6,7,4] [] [] t153316 = true := by
  dsimp only [t153316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185139_ok,t185140_ok,t185141_ok]
  decide +kernel
def t153315 : CertTree := (.branch false t185136 [(2,t185137),(5,t185138)])
theorem t153315_ok : checkTreeNode 11 72 12 [1,8,0,2,3,0,10,6,7,4] [] [] t153315 = true := by
  dsimp only [t153315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185136_ok,t185137_ok,t185138_ok]
  decide +kernel
def t153314 : CertTree := (.conflictDup 5 7 7 10)
theorem t153314_ok : checkTreeNode 11 72 12 [1,9,0,2,3,11,7,6,8,4] [] [] t153314 = true := by
  decide +kernel
def t153313 : CertTree := (.conflictDup 1 5 6 10)
theorem t153313_ok : checkTreeNode 11 72 12 [1,9,11,2,3,0,7,6,8,4] [] [] t153313 = true := by
  decide +kernel
def t153312 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153312_ok : checkTreeNode 11 72 12 [1,9,0,2,3,0,7,6,8,4] [11] [] t153312 = true := by
  decide +kernel
def t153311 : CertTree := (.conflictDup 3 6 6 8)
theorem t153311_ok : checkTreeNode 11 72 12 [1,7,0,2,3,11,10,6,9,4] [] [] t153311 = true := by
  decide +kernel
def t153310 : CertTree := (.conflictDup 2 4 8 10)
theorem t153310_ok : checkTreeNode 11 72 12 [1,7,11,2,3,0,10,6,9,4] [] [] t153310 = true := by
  decide +kernel
def t153309 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153309_ok : checkTreeNode 11 72 12 [1,7,0,2,3,0,10,6,9,4] [11] [] t153309 = true := by
  decide +kernel
def t153308 : CertTree := (.conflictDup 4 6 8 10)
theorem t153308_ok : checkTreeNode 11 72 12 [1,7,0,2,3,11,9,6,10,4] [] [] t153308 = true := by
  decide +kernel
def t153307 : CertTree := (.conflictDup 1 4 7 10)
theorem t153307_ok : checkTreeNode 11 72 12 [1,7,11,2,3,0,9,6,10,4] [] [] t153307 = true := by
  decide +kernel
def t153306 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153306_ok : checkTreeNode 11 72 12 [1,7,0,2,3,0,9,6,10,4] [11] [] t153306 = true := by
  decide +kernel
def t115818 : CertTree := (.branch false t153600 [(2,t153601),(5,t153602),(6,t153603)])
theorem t115818_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,0,9,3,7] [] [] t115818 = true := by
  dsimp only [t115818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153600_ok,t153601_ok,t153602_ok,t153603_ok]
  decide +kernel
def t115817 : CertTree := (.branch false t153596 [(2,t153597),(5,t153598),(7,t153599)])
theorem t115817_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,9,0,3,7] [] [] t115817 = true := by
  dsimp only [t115817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153596_ok,t153597_ok,t153598_ok,t153599_ok]
  decide +kernel
def t115816 : CertTree := (.branch false t153592 [(2,t153593),(6,t153594),(7,t153595)])
theorem t115816_ok : checkTreeNode 11 72 11 [1,4,0,2,6,9,0,0,3,7] [] [] t115816 = true := by
  dsimp only [t115816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153592_ok,t153593_ok,t153594_ok,t153595_ok]
  decide +kernel
def t115815 : CertTree := (.branch false t153589 [(2,t153590),(5,t153591)])
theorem t115815_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,7,10,3,9] [] [] t115815 = true := by
  dsimp only [t115815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153589_ok,t153590_ok,t153591_ok]
  decide +kernel
def t115814 : CertTree := (.branch false t153586 [(2,t153587),(7,t153588)])
theorem t115814_ok : checkTreeNode 11 72 11 [1,4,0,2,6,10,7,0,3,9] [] [] t115814 = true := by
  dsimp only [t115814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153586_ok,t153587_ok,t153588_ok]
  decide +kernel
def t115813 : CertTree := (.conflictDup 2 4 8 10)
theorem t115813_ok : checkTreeNode 11 72 11 [1,4,10,2,6,0,7,0,3,9] [] [] t115813 = true := by
  decide +kernel
def t115812 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t115812_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,7,0,3,9] [10] [] t115812 = true := by
  decide +kernel
def t115811 : CertTree := (.conflictDup 4 6 7 9)
theorem t115811_ok : checkTreeNode 11 72 11 [1,4,0,2,6,7,0,10,3,9] [] [] t115811 = true := by
  decide +kernel
def t115810 : CertTree := (.dual 13 [(1,p 0x1529071483094144a083c618830c2)] [])
theorem t115810_ok : checkTreeNode 11 72 11 [1,4,0,2,6,7,10,0,3,9] [] [] t115810 = true := by
  decide +kernel
def t115809 : CertTree := (.conflictDup 2 4 8 10)
theorem t115809_ok : checkTreeNode 11 72 11 [1,4,10,2,6,7,0,0,3,9] [] [] t115809 = true := by
  decide +kernel
def t115808 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t115808_ok : checkTreeNode 11 72 11 [1,4,0,2,6,7,0,0,3,9] [10] [] t115808 = true := by
  decide +kernel
def t115460 : CertTree := (.branch false t153333 [(2,t153334),(5,t153335),(6,t153336)])
theorem t115460_ok : checkTreeNode 11 72 11 [1,8,0,2,3,0,0,7,6,4] [] [] t115460 = true := by
  dsimp only [t115460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153333_ok,t153334_ok,t153335_ok,t153336_ok]
  decide +kernel
def t115459 : CertTree := (.branch false t153329 [(2,t153330),(5,t153331),(7,t153332)])
theorem t115459_ok : checkTreeNode 11 72 11 [1,8,0,2,3,0,7,0,6,4] [] [] t115459 = true := by
  dsimp only [t115459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153329_ok,t153330_ok,t153331_ok,t153332_ok]
  decide +kernel
def t115458 : CertTree := (.branch false t153325 [(2,t153326),(5,t153327),(6,t153328)])
theorem t115458_ok : checkTreeNode 11 72 11 [1,7,0,2,3,0,0,9,6,4] [] [] t115458 = true := by
  dsimp only [t115458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153325_ok,t153326_ok,t153327_ok,t153328_ok]
  decide +kernel
def t115457 : CertTree := (.branch false t153321 [(2,t153322),(5,t153323),(7,t153324)])
theorem t115457_ok : checkTreeNode 11 72 11 [1,7,0,2,3,0,9,0,6,4] [] [] t115457 = true := by
  dsimp only [t115457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153321_ok,t153322_ok,t153323_ok,t153324_ok]
  decide +kernel
def t115456 : CertTree := (.branch false t153317 [(2,t153318),(6,t153319),(7,t153320)])
theorem t115456_ok : checkTreeNode 11 72 11 [1,7,0,2,3,9,0,0,6,4] [] [] t115456 = true := by
  dsimp only [t115456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153317_ok,t153318_ok,t153319_ok,t153320_ok]
  decide +kernel
def t115455 : CertTree := (.advance 8 10 t153316)
theorem t115455_ok : checkTreeNode 11 72 11 [1,9,0,2,3,0,8,6,7,4] [] [] t115455 = true := by
  dsimp only [t115455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153316_ok]
  decide +kernel
def t115454 : CertTree := (.advance 8 10 t153315)
theorem t115454_ok : checkTreeNode 11 72 11 [1,8,0,2,3,0,10,6,7,4] [] [] t115454 = true := by
  dsimp only [t115454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153315_ok]
  decide +kernel
def t115453 : CertTree := (.conflictDup 4 6 7 9)
theorem t115453_ok : checkTreeNode 11 72 11 [1,8,0,2,3,10,0,6,7,4] [] [] t115453 = true := by
  decide +kernel
def t115452 : CertTree := (.dual 4 [(1,p 0x89e318a),(1,p 0x1e318c)] [])
theorem t115452_ok : checkTreeNode 11 72 11 [1,8,10,2,3,0,0,6,7,4] [] [] t115452 = true := by
  decide +kernel
def t115451 : CertTree := (.dual 9 [(1,p 0x153c731431882c518818c2),(2,p 0xf34631418c6)] [])
theorem t115451_ok : checkTreeNode 11 72 11 [1,8,0,2,3,0,0,6,7,4] [10] [] t115451 = true := by
  decide +kernel
def t115450 : CertTree := (.branch false t153312 [(2,t153313),(5,t153314)])
theorem t115450_ok : checkTreeNode 11 72 11 [1,9,0,2,3,0,7,6,8,4] [] [] t115450 = true := by
  dsimp only [t115450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153312_ok,t153313_ok,t153314_ok]
  decide +kernel
def t115449 : CertTree := (.branch false t153309 [(2,t153310),(5,t153311)])
theorem t115449_ok : checkTreeNode 11 72 11 [1,7,0,2,3,0,10,6,9,4] [] [] t115449 = true := by
  dsimp only [t115449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153309_ok,t153310_ok,t153311_ok]
  decide +kernel
def t115448 : CertTree := (.conflictDup 4 6 8 10)
theorem t115448_ok : checkTreeNode 11 72 11 [1,7,0,2,3,10,0,6,9,4] [] [] t115448 = true := by
  decide +kernel
def t115447 : CertTree := (.conflictDup 1 4 7 10)
theorem t115447_ok : checkTreeNode 11 72 11 [1,7,10,2,3,0,0,6,9,4] [] [] t115447 = true := by
  decide +kernel
def t115446 : CertTree := (.dual 9998 [(833,p 0x153c731439882c518828c2),(2500,p 0xf34631418c6),(1667,p 0x39ce)] [])
theorem t115446_ok : checkTreeNode 11 72 11 [1,7,0,2,3,0,0,6,9,4] [10] [] t115446 = true := by
  decide +kernel
def t115445 : CertTree := (.branch false t153306 [(2,t153307),(5,t153308)])
theorem t115445_ok : checkTreeNode 11 72 11 [1,7,0,2,3,0,9,6,10,4] [] [] t115445 = true := by
  dsimp only [t115445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153306_ok,t153307_ok,t153308_ok]
  decide +kernel
def t115444 : CertTree := (.conflictDup 3 6 6 8)
theorem t115444_ok : checkTreeNode 11 72 11 [1,7,0,2,3,10,9,6,0,4] [] [] t115444 = true := by
  decide +kernel
def t115443 : CertTree := (.conflictDup 2 5 6 8)
theorem t115443_ok : checkTreeNode 11 72 11 [1,7,10,2,3,0,9,6,0,4] [] [] t115443 = true := by
  decide +kernel
def t115442 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t115442_ok : checkTreeNode 11 72 11 [1,7,0,2,3,0,9,6,0,4] [10] [] t115442 = true := by
  decide +kernel
def t115441 : CertTree := (.conflictDup 3 6 8 10)
theorem t115441_ok : checkTreeNode 11 72 11 [1,7,0,2,3,9,0,6,10,4] [] [] t115441 = true := by
  decide +kernel
def t115440 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2),(4,p 0x4a52)] [])
theorem t115440_ok : checkTreeNode 11 72 11 [1,7,0,2,3,9,10,6,0,4] [] [] t115440 = true := by
  decide +kernel
def t115439 : CertTree := (.conflictDup 2 4 4 6)
theorem t115439_ok : checkTreeNode 11 72 11 [1,7,10,2,3,9,0,6,0,4] [] [] t115439 = true := by
  decide +kernel
def t115438 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t115438_ok : checkTreeNode 11 72 11 [1,7,0,2,3,9,0,6,0,4] [10] [] t115438 = true := by
  decide +kernel
def t77376 : CertTree := (.advance 8 10 t115818)
theorem t77376_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,0,9,3,7] [] [] t77376 = true := by
  dsimp only [t77376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115818_ok]
  decide +kernel
def t77375 : CertTree := (.advance 8 10 t115817)
theorem t77375_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,9,0,3,7] [] [] t77375 = true := by
  dsimp only [t77375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115817_ok]
  decide +kernel
def t77374 : CertTree := (.advance 8 10 t115816)
theorem t77374_ok : checkTreeNode 11 72 10 [1,4,0,2,6,9,0,0,3,7] [] [] t77374 = true := by
  dsimp only [t77374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115816_ok]
  decide +kernel
def t77373 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t77373_ok : checkTreeNode 11 72 10 [1,4,9,2,6,0,0,0,3,7] [] [] t77373 = true := by
  decide +kernel
def t77372 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t77372_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,0,0,3,7] [9] [] t77372 = true := by
  decide +kernel
def t77371 : CertTree := (.dual 10000 [(1111,p 0x133c631431882c518828c2),(5556,p 0x1e318c)] [])
theorem t77371_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,0,7,3,9] [] [] t77371 = true := by
  decide +kernel
def t77370 : CertTree := (.dual 9999 [(667,p 0xa94a48a520528e4c731439882c518820c2),(666,p 0xa94a48a520528e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t77370_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,9,7,3,0] [] [] t77370 = true := by
  decide +kernel
def t77369 : CertTree := (.dual 10000 [(847,p 0xa94a48a520a94730839439c834518828c2),(170,p 0x2a529229482639cc2c518828c2),(5254,p 0x5294)] [])
theorem t77369_ok : checkTreeNode 11 72 10 [1,4,0,2,6,9,0,7,3,0] [] [] t77369 = true := by
  decide +kernel
def t77368 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t77368_ok : checkTreeNode 11 72 10 [1,4,9,2,6,0,0,7,3,0] [] [] t77368 = true := by
  decide +kernel
def t77367 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t77367_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,0,7,3,0] [9] [] t77367 = true := by
  decide +kernel
def t77366 : CertTree := (.branch false t115812 [(2,t115813),(5,t115814),(7,t115815)])
theorem t77366_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,7,0,3,9] [] [] t77366 = true := by
  dsimp only [t77366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115812_ok,t115813_ok,t115814_ok,t115815_ok]
  decide +kernel
def t77365 : CertTree := (.dual 9999 [(667,p 0xa94a48a520528e4c731439882c518820c2),(666,p 0xa94a48a520528e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t77365_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,7,9,3,0] [] [] t77365 = true := by
  decide +kernel
def t77364 : CertTree := (.dual 5000 [(345,p 0xa94a4952907128309414420834518828c2),(172,p 0x1529492a4a0e2c518828c2),(345,p 0xa5284210)] [])
theorem t77364_ok : checkTreeNode 11 72 10 [1,4,0,2,6,9,7,0,3,0] [] [] t77364 = true := by
  decide +kernel
def t77363 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t77363_ok : checkTreeNode 11 72 10 [1,4,9,2,6,0,7,0,3,0] [] [] t77363 = true := by
  decide +kernel
def t77362 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t77362_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,7,0,3,0] [9] [] t77362 = true := by
  decide +kernel
def t77361 : CertTree := (.branch false t115808 [(2,t115809),(6,t115810),(7,t115811)])
theorem t77361_ok : checkTreeNode 11 72 10 [1,4,0,2,6,7,0,0,3,9] [] [] t77361 = true := by
  dsimp only [t77361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115808_ok,t115809_ok,t115810_ok,t115811_ok]
  decide +kernel
def t77360 : CertTree := (.dual 10002 [(645,p 0xa94a48a520a92730939441c834618828c2),(323,p 0x54a52452904c739839ca2c518828c2),(645,p 0xa52839ce)] [])
theorem t77360_ok : checkTreeNode 11 72 10 [1,4,0,2,6,7,0,9,3,0] [] [] t77360 = true := by
  decide +kernel
def t77359 : CertTree := (.dual 5000 [(345,p 0xa94a4952907128309414420834518828c2),(172,p 0x1529492a4a0e2c518828c2),(345,p 0xa5284210)] [])
theorem t77359_ok : checkTreeNode 11 72 10 [1,4,0,2,6,7,9,0,3,0] [] [] t77359 = true := by
  decide +kernel
def t77358 : CertTree := (.conflictDup 1 3 4 6)
theorem t77358_ok : checkTreeNode 11 72 10 [1,4,9,2,6,7,0,0,3,0] [] [] t77358 = true := by
  decide +kernel
def t77357 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t77357_ok : checkTreeNode 11 72 10 [1,4,0,2,6,7,0,0,3,0] [9] [] t77357 = true := by
  decide +kernel
def t76899 : CertTree := (.conflictDup 5 7 7 10)
theorem t76899_ok : checkTreeNode 11 72 10 [1,0,0,2,3,9,8,7,6,4] [] [] t76899 = true := by
  decide +kernel
def t76898 : CertTree := (.dual 8 [(1,p 0x447314398818c3162882)] [])
theorem t76898_ok : checkTreeNode 11 72 10 [1,0,9,2,3,0,8,7,6,4] [] [] t76898 = true := by
  decide +kernel
def t76897 : CertTree := (.conflictDup 0 2 8 10)
theorem t76897_ok : checkTreeNode 11 72 10 [1,9,0,2,3,0,8,7,6,4] [] [] t76897 = true := by
  decide +kernel
def t76896 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t76896_ok : checkTreeNode 11 72 10 [1,0,0,2,3,0,8,7,6,4] [9] [] t76896 = true := by
  decide +kernel
def t76895 : CertTree := (.advance 8 10 t115460)
theorem t76895_ok : checkTreeNode 11 72 10 [1,8,0,2,3,0,0,7,6,4] [] [] t76895 = true := by
  dsimp only [t76895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115460_ok]
  decide +kernel
def t76894 : CertTree := (.conflictDup 3 6 7 9)
theorem t76894_ok : checkTreeNode 11 72 10 [1,0,0,2,3,9,7,8,6,4] [] [] t76894 = true := by
  decide +kernel
def t76893 : CertTree := (.conflictDup 2 5 7 9)
theorem t76893_ok : checkTreeNode 11 72 10 [1,0,9,2,3,0,7,8,6,4] [] [] t76893 = true := by
  decide +kernel
def t76892 : CertTree := (.conflictDup 0 2 8 10)
theorem t76892_ok : checkTreeNode 11 72 10 [1,9,0,2,3,0,7,8,6,4] [] [] t76892 = true := by
  decide +kernel
def t76891 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t76891_ok : checkTreeNode 11 72 10 [1,0,0,2,3,0,7,8,6,4] [9] [] t76891 = true := by
  decide +kernel
def t76890 : CertTree := (.advance 8 10 t115459)
theorem t76890_ok : checkTreeNode 11 72 10 [1,8,0,2,3,0,7,0,6,4] [] [] t76890 = true := by
  dsimp only [t76890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115459_ok]
  decide +kernel
def t76889 : CertTree := (.advance 8 10 t115458)
theorem t76889_ok : checkTreeNode 11 72 10 [1,7,0,2,3,0,0,9,6,4] [] [] t76889 = true := by
  dsimp only [t76889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115458_ok]
  decide +kernel
def t76888 : CertTree := (.advance 8 10 t115457)
theorem t76888_ok : checkTreeNode 11 72 10 [1,7,0,2,3,0,9,0,6,4] [] [] t76888 = true := by
  dsimp only [t76888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115457_ok]
  decide +kernel
def t76887 : CertTree := (.advance 8 10 t115456)
theorem t76887_ok : checkTreeNode 11 72 10 [1,7,0,2,3,9,0,0,6,4] [] [] t76887 = true := by
  dsimp only [t76887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115456_ok]
  decide +kernel
def t76886 : CertTree := (.dual 8 [(1,p 0x2a89e398a),(4,p 0x89e318c)] [])
theorem t76886_ok : checkTreeNode 11 72 10 [1,7,9,2,3,0,0,0,6,4] [] [] t76886 = true := by
  decide +kernel
def t76885 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t76885_ok : checkTreeNode 11 72 10 [1,7,0,2,3,0,0,0,6,4] [9] [] t76885 = true := by
  decide +kernel
def t76884 : CertTree := (.conflictDup 5 7 7 10)
theorem t76884_ok : checkTreeNode 11 72 10 [1,0,0,2,3,9,8,6,7,4] [] [] t76884 = true := by
  decide +kernel
def t76883 : CertTree := (.conflictDup 2 4 8 10)
theorem t76883_ok : checkTreeNode 11 72 10 [1,0,9,2,3,0,8,6,7,4] [] [] t76883 = true := by
  decide +kernel
def t76882 : CertTree := (.advance 0 2 t115455)
theorem t76882_ok : checkTreeNode 11 72 10 [1,9,0,2,3,0,8,6,7,4] [] [] t76882 = true := by
  dsimp only [t76882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115455_ok]
  decide +kernel
def t76881 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t76881_ok : checkTreeNode 11 72 10 [1,0,0,2,3,0,8,6,7,4] [9] [] t76881 = true := by
  decide +kernel
def t76880 : CertTree := (.branch false t115451 [(2,t115452),(5,t115453),(6,t115454)])
theorem t76880_ok : checkTreeNode 11 72 10 [1,8,0,2,3,0,0,6,7,4] [] [] t76880 = true := by
  dsimp only [t76880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115451_ok,t115452_ok,t115453_ok,t115454_ok]
  decide +kernel
def t76879 : CertTree := (.conflictDup 4 6 8 10)
theorem t76879_ok : checkTreeNode 11 72 10 [1,0,0,2,3,9,7,6,8,4] [] [] t76879 = true := by
  decide +kernel
def t76878 : CertTree := (.conflictDup 2 5 7 9)
theorem t76878_ok : checkTreeNode 11 72 10 [1,0,9,2,3,0,7,6,8,4] [] [] t76878 = true := by
  decide +kernel
def t76877 : CertTree := (.advance 0 2 t115450)
theorem t76877_ok : checkTreeNode 11 72 10 [1,9,0,2,3,0,7,6,8,4] [] [] t76877 = true := by
  dsimp only [t76877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115450_ok]
  decide +kernel
def t76876 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t76876_ok : checkTreeNode 11 72 10 [1,0,0,2,3,0,7,6,8,4] [9] [] t76876 = true := by
  decide +kernel
def t76875 : CertTree := (.branch false t115446 [(2,t115447),(5,t115448),(6,t115449)])
theorem t76875_ok : checkTreeNode 11 72 10 [1,7,0,2,3,0,0,6,9,4] [] [] t76875 = true := by
  dsimp only [t76875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115446_ok,t115447_ok,t115448_ok,t115449_ok]
  decide +kernel
def t76874 : CertTree := (.branch false t115442 [(2,t115443),(5,t115444),(8,t115445)])
theorem t76874_ok : checkTreeNode 11 72 10 [1,7,0,2,3,0,9,6,0,4] [] [] t76874 = true := by
  dsimp only [t76874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115442_ok,t115443_ok,t115444_ok,t115445_ok]
  decide +kernel
def t76873 : CertTree := (.branch false t115438 [(2,t115439),(6,t115440),(8,t115441)])
theorem t76873_ok : checkTreeNode 11 72 10 [1,7,0,2,3,9,0,6,0,4] [] [] t76873 = true := by
  dsimp only [t76873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115438_ok,t115439_ok,t115440_ok,t115441_ok]
  decide +kernel
def t76872 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t76872_ok : checkTreeNode 11 72 10 [1,7,9,2,3,0,0,6,0,4] [] [] t76872 = true := by
  decide +kernel
def t76871 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t76871_ok : checkTreeNode 11 72 10 [1,7,0,2,3,0,0,6,0,4] [9] [] t76871 = true := by
  decide +kernel
def t44233 : CertTree := (.branch false t77372 [(2,t77373),(5,t77374),(6,t77375),(7,t77376)])
theorem t44233_ok : checkTreeNode 11 72 9 [1,4,0,2,6,0,0,0,3,7] [] [] t44233 = true := by
  dsimp only [t44233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77372_ok,t77373_ok,t77374_ok,t77375_ok,t77376_ok]
  decide +kernel
def t44232 : CertTree := (.branch false t77367 [(2,t77368),(5,t77369),(6,t77370),(9,t77371)])
theorem t44232_ok : checkTreeNode 11 72 9 [1,4,0,2,6,0,0,7,3,0] [] [] t44232 = true := by
  dsimp only [t44232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77367_ok,t77368_ok,t77369_ok,t77370_ok,t77371_ok]
  decide +kernel
def t44231 : CertTree := (.branch false t77362 [(2,t77363),(5,t77364),(7,t77365),(9,t77366)])
theorem t44231_ok : checkTreeNode 11 72 9 [1,4,0,2,6,0,7,0,3,0] [] [] t44231 = true := by
  dsimp only [t44231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77362_ok,t77363_ok,t77364_ok,t77365_ok,t77366_ok]
  decide +kernel
def t44230 : CertTree := (.branch false t77357 [(2,t77358),(6,t77359),(7,t77360),(9,t77361)])
theorem t44230_ok : checkTreeNode 11 72 9 [1,4,0,2,6,7,0,0,3,0] [] [] t44230 = true := by
  dsimp only [t44230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77357_ok,t77358_ok,t77359_ok,t77360_ok,t77361_ok]
  decide +kernel
def t43786 : CertTree := (.branch false t76896 [(1,t76897),(2,t76898),(5,t76899)])
theorem t43786_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,8,7,6,4] [] [] t43786 = true := by
  dsimp only [t43786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76896_ok,t76897_ok,t76898_ok,t76899_ok]
  decide +kernel
def t43785 : CertTree := (.conflictDup 3 6 7 9)
theorem t43785_ok : checkTreeNode 11 72 9 [1,0,0,2,3,8,0,7,6,4] [] [] t43785 = true := by
  decide +kernel
def t43784 : CertTree := (.conflictDup 2 4 8 10)
theorem t43784_ok : checkTreeNode 11 72 9 [1,0,8,2,3,0,0,7,6,4] [] [] t43784 = true := by
  decide +kernel
def t43783 : CertTree := (.advance 0 2 t76895)
theorem t43783_ok : checkTreeNode 11 72 9 [1,8,0,2,3,0,0,7,6,4] [] [] t43783 = true := by
  dsimp only [t43783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76895_ok]
  decide +kernel
def t43782 : CertTree := (.dual 10004 [(78,p 0x2aa92628931069a2882),(310,p 0x2a98e62863105922082),(620,p 0x2a98c62863105922082),(310,p 0x2a88c62863105922082),(232,p 0x1e68c628631048a1082),(698,p 0x18c60a1082)] [])
theorem t43782_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,0,7,6,4] [8] [] t43782 = true := by
  decide +kernel
def t43781 : CertTree := (.branch false t76891 [(1,t76892),(2,t76893),(5,t76894)])
theorem t43781_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,7,8,6,4] [] [] t43781 = true := by
  dsimp only [t43781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76891_ok,t76892_ok,t76893_ok,t76894_ok]
  decide +kernel
def t43780 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t43780_ok : checkTreeNode 11 72 9 [1,0,0,2,3,8,7,0,6,4] [] [] t43780 = true := by
  decide +kernel
def t43779 : CertTree := (.conflictDup 2 4 8 10)
theorem t43779_ok : checkTreeNode 11 72 9 [1,0,8,2,3,0,7,0,6,4] [] [] t43779 = true := by
  decide +kernel
def t43778 : CertTree := (.advance 0 2 t76890)
theorem t43778_ok : checkTreeNode 11 72 9 [1,8,0,2,3,0,7,0,6,4] [] [] t43778 = true := by
  dsimp only [t43778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76890_ok]
  decide +kernel
def t43777 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t43777_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,7,0,6,4] [8] [] t43777 = true := by
  decide +kernel
def t43776 : CertTree := (.branch false t76885 [(2,t76886),(5,t76887),(6,t76888),(7,t76889)])
theorem t43776_ok : checkTreeNode 11 72 9 [1,7,0,2,3,0,0,0,6,4] [] [] t43776 = true := by
  dsimp only [t43776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76885_ok,t76886_ok,t76887_ok,t76888_ok,t76889_ok]
  decide +kernel
def t43775 : CertTree := (.branch false t76881 [(1,t76882),(2,t76883),(5,t76884)])
theorem t43775_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,8,6,7,4] [] [] t43775 = true := by
  dsimp only [t43775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76881_ok,t76882_ok,t76883_ok,t76884_ok]
  decide +kernel
def t43774 : CertTree := (.conflictDup 4 6 8 10)
theorem t43774_ok : checkTreeNode 11 72 9 [1,0,0,2,3,8,0,6,7,4] [] [] t43774 = true := by
  decide +kernel
def t43773 : CertTree := (.conflictDup 2 5 7 9)
theorem t43773_ok : checkTreeNode 11 72 9 [1,0,8,2,3,0,0,6,7,4] [] [] t43773 = true := by
  decide +kernel
def t43772 : CertTree := (.advance 0 2 t76880)
theorem t43772_ok : checkTreeNode 11 72 9 [1,8,0,2,3,0,0,6,7,4] [] [] t43772 = true := by
  dsimp only [t43772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76880_ok]
  decide +kernel
def t43771 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t43771_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,0,6,7,4] [8] [] t43771 = true := by
  decide +kernel
def t43770 : CertTree := (.branch false t76876 [(1,t76877),(2,t76878),(5,t76879)])
theorem t43770_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,7,6,8,4] [] [] t43770 = true := by
  dsimp only [t43770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76876_ok,t76877_ok,t76878_ok,t76879_ok]
  decide +kernel
def t43769 : CertTree := (.conflictDup 3 6 6 8)
theorem t43769_ok : checkTreeNode 11 72 9 [1,0,0,2,3,8,7,6,0,4] [] [] t43769 = true := by
  decide +kernel
def t43768 : CertTree := (.conflictDup 2 5 6 8)
theorem t43768_ok : checkTreeNode 11 72 9 [1,0,8,2,3,0,7,6,0,4] [] [] t43768 = true := by
  decide +kernel
def t43767 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314418834518828c2),(4,p 0x4a52)] [])
theorem t43767_ok : checkTreeNode 11 72 9 [1,8,0,2,3,0,7,6,0,4] [] [] t43767 = true := by
  decide +kernel
def t43766 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t43766_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,7,6,0,4] [8] [] t43766 = true := by
  decide +kernel
def t43765 : CertTree := (.conflictDup 3 6 8 10)
theorem t43765_ok : checkTreeNode 11 72 9 [1,0,0,2,3,7,0,6,8,4] [] [] t43765 = true := by
  decide +kernel
def t43764 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t43764_ok : checkTreeNode 11 72 9 [1,0,0,2,3,7,8,6,0,4] [] [] t43764 = true := by
  decide +kernel
def t43763 : CertTree := (.conflictDup 2 4 4 6)
theorem t43763_ok : checkTreeNode 11 72 9 [1,0,8,2,3,7,0,6,0,4] [] [] t43763 = true := by
  decide +kernel
def t43762 : CertTree := (.dual 9997 [(833,p 0x54a4a0a90730839441c834618830c2),(1667,p 0xa4a439ce),(833,p 0x4a52)] [])
theorem t43762_ok : checkTreeNode 11 72 9 [1,8,0,2,3,7,0,6,0,4] [] [] t43762 = true := by
  decide +kernel
def t43761 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t43761_ok : checkTreeNode 11 72 9 [1,0,0,2,3,7,0,6,0,4] [8] [] t43761 = true := by
  decide +kernel
def t43760 : CertTree := (.branch false t76871 [(2,t76872),(5,t76873),(6,t76874),(8,t76875)])
theorem t43760_ok : checkTreeNode 11 72 9 [1,7,0,2,3,0,0,6,0,4] [] [] t43760 = true := by
  dsimp only [t43760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76871_ok,t76872_ok,t76873_ok,t76874_ok,t76875_ok]
  decide +kernel
def t21662 : CertTree := (.advance 3 5 t44233)
theorem t21662_ok : checkTreeNode 11 72 8 [1,4,0,2,6,0,0,0,3,7] [] [] t21662 = true := by
  dsimp only [t21662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44233_ok]
  decide +kernel
def t21661 : CertTree := (.advance 3 5 t44232)
theorem t21661_ok : checkTreeNode 11 72 8 [1,4,0,2,6,0,0,7,3,0] [] [] t21661 = true := by
  dsimp only [t21661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44232_ok]
  decide +kernel
def t21660 : CertTree := (.advance 3 5 t44231)
theorem t21660_ok : checkTreeNode 11 72 8 [1,4,0,2,6,0,7,0,3,0] [] [] t21660 = true := by
  dsimp only [t21660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44231_ok]
  decide +kernel
def t21659 : CertTree := (.advance 3 5 t44230)
theorem t21659_ok : checkTreeNode 11 72 8 [1,4,0,2,6,7,0,0,3,0] [] [] t21659 = true := by
  dsimp only [t21659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44230_ok]
  decide +kernel
def t21658 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t21658_ok : checkTreeNode 11 72 8 [1,4,7,2,6,0,0,0,3,0] [] [] t21658 = true := by
  decide +kernel
def t21657 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t21657_ok : checkTreeNode 11 72 8 [1,4,0,2,6,0,0,0,3,0] [7] [] t21657 = true := by
  decide +kernel
def t21346 : CertTree := (.branch false t43782 [(1,t43783),(2,t43784),(5,t43785),(6,t43786)])
theorem t21346_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,0,7,6,4] [] [] t21346 = true := by
  dsimp only [t21346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43782_ok,t43783_ok,t43784_ok,t43785_ok,t43786_ok]
  decide +kernel
def t21345 : CertTree := (.branch false t43777 [(1,t43778),(2,t43779),(5,t43780),(7,t43781)])
theorem t21345_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,7,0,6,4] [] [] t21345 = true := by
  dsimp only [t21345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43777_ok,t43778_ok,t43779_ok,t43780_ok,t43781_ok]
  decide +kernel
def t21344 : CertTree := (.conflictDup 4 6 8 10)
theorem t21344_ok : checkTreeNode 11 72 8 [1,0,0,2,3,7,0,0,6,4] [] [] t21344 = true := by
  decide +kernel
def t21343 : CertTree := (.dual 5000 [(156,p 0x555548314398818c3162882),(469,p 0x5553c7314398818c3162882)] [])
theorem t21343_ok : checkTreeNode 11 72 8 [1,0,7,2,3,0,0,0,6,4] [] [] t21343 = true := by
  decide +kernel
def t21342 : CertTree := (.advance 0 2 t43776)
theorem t21342_ok : checkTreeNode 11 72 8 [1,7,0,2,3,0,0,0,6,4] [] [] t21342 = true := by
  dsimp only [t21342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43776_ok]
  decide +kernel
def t21341 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t21341_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,0,0,6,4] [7] [] t21341 = true := by
  decide +kernel
def t21340 : CertTree := (.branch false t43771 [(1,t43772),(2,t43773),(5,t43774),(6,t43775)])
theorem t21340_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,0,6,7,4] [] [] t21340 = true := by
  dsimp only [t21340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43771_ok,t43772_ok,t43773_ok,t43774_ok,t43775_ok]
  decide +kernel
def t21339 : CertTree := (.branch false t43766 [(1,t43767),(2,t43768),(5,t43769),(8,t43770)])
theorem t21339_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,7,6,0,4] [] [] t21339 = true := by
  dsimp only [t21339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43766_ok,t43767_ok,t43768_ok,t43769_ok,t43770_ok]
  decide +kernel
def t21338 : CertTree := (.branch false t43761 [(1,t43762),(2,t43763),(6,t43764),(8,t43765)])
theorem t21338_ok : checkTreeNode 11 72 8 [1,0,0,2,3,7,0,6,0,4] [] [] t21338 = true := by
  dsimp only [t21338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43761_ok,t43762_ok,t43763_ok,t43764_ok,t43765_ok]
  decide +kernel
def t21337 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t21337_ok : checkTreeNode 11 72 8 [1,0,7,2,3,0,0,6,0,4] [] [] t21337 = true := by
  decide +kernel
def t21336 : CertTree := (.advance 0 2 t43760)
theorem t21336_ok : checkTreeNode 11 72 8 [1,7,0,2,3,0,0,6,0,4] [] [] t21336 = true := by
  dsimp only [t21336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43760_ok]
  decide +kernel
def t21335 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t21335_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,0,6,0,4] [7] [] t21335 = true := by
  decide +kernel
def t8140 : CertTree := (.branch false t21657 [(2,t21658),(5,t21659),(6,t21660),(7,t21661),(9,t21662)])
theorem t8140_ok : checkTreeNode 11 72 7 [1,4,0,2,6,0,0,0,3,0] [] [] t8140 = true := by
  dsimp only [t8140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21657_ok,t21658_ok,t21659_ok,t21660_ok,t21661_ok,t21662_ok]
  decide +kernel
def t8139 : CertTree := (.dual 8 [(1,p 0x2a52924cf1ce61a2948),(2,p 0xa94a4933c7398314a),(1,p 0xa94a4933c7398294a)] [])
theorem t8139_ok : checkTreeNode 11 72 7 [1,4,6,2,0,0,0,0,3,0] [] [] t8139 = true := by
  decide +kernel
def t8138 : CertTree := (.dual 30 [(1,p 0x54a524aaaaa2394834518828c2),(2,p 0x54a524aaa89e31482c418820c2),(2,p 0x54a524a9e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t8138_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,0,0,3,0] [6] [] t8138 = true := by
  decide +kernel
def t7905 : CertTree := (.branch false t21341 [(1,t21342),(2,t21343),(5,t21344),(6,t21345),(7,t21346)])
theorem t7905_ok : checkTreeNode 11 72 7 [1,0,0,2,3,0,0,0,6,4] [] [] t7905 = true := by
  dsimp only [t7905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21341_ok,t21342_ok,t21343_ok,t21344_ok,t21345_ok,t21346_ok]
  decide +kernel
def t7904 : CertTree := (.branch false t21335 [(1,t21336),(2,t21337),(5,t21338),(6,t21339),(8,t21340)])
theorem t7904_ok : checkTreeNode 11 72 7 [1,0,0,2,3,0,0,6,0,4] [] [] t7904 = true := by
  dsimp only [t7904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21335_ok,t21336_ok,t21337_ok,t21338_ok,t21339_ok,t21340_ok]
  decide +kernel
end Pure11L72
