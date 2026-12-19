import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228241 : CertTree := (.conflictDup 1 4 7 10)
theorem t228241_ok : checkTreeNode 11 72 16 [4,8,13,1,10,6,3,15,5,2] [] [] t228241 = true := by
  decide +kernel
def t228240 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228240_ok : checkTreeNode 11 72 16 [4,8,13,1,10,6,3,0,5,2] [15] [] t228240 = true := by
  decide +kernel
def t225274 : CertTree := (.branch false t228240 [(7,t228241)])
theorem t225274_ok : checkTreeNode 11 72 15 [4,8,13,1,10,6,3,0,5,2] [] [] t225274 = true := by
  dsimp only [t225274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228240_ok,t228241_ok]
  decide +kernel
def t219110 : CertTree := (.conflictDup 3 7 7 10)
theorem t219110_ok : checkTreeNode 11 72 14 [4,8,0,1,10,6,3,13,5,2] [] [] t219110 = true := by
  decide +kernel
def t219109 : CertTree := (.advance 2 4 t225274)
theorem t219109_ok : checkTreeNode 11 72 14 [4,8,13,1,10,6,3,0,5,2] [] [] t219109 = true := by
  dsimp only [t219109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225274_ok]
  decide +kernel
def t219108 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219108_ok : checkTreeNode 11 72 14 [4,8,0,1,10,6,3,0,5,2] [13] [] t219108 = true := by
  decide +kernel
def t219107 : CertTree := (.conflictDup 1 3 7 9)
theorem t219107_ok : checkTreeNode 11 72 14 [4,8,10,1,0,6,3,13,5,2] [] [] t219107 = true := by
  decide +kernel
def t219106 : CertTree := (.conflictDup 0 3 4 7)
theorem t219106_ok : checkTreeNode 11 72 14 [4,8,10,1,13,6,3,0,5,2] [] [] t219106 = true := by
  decide +kernel
def t219105 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t219105_ok : checkTreeNode 11 72 14 [4,8,10,1,0,6,3,0,5,2] [13] [] t219105 = true := by
  decide +kernel
def t219104 : CertTree := (.conflictDup 3 7 7 9)
theorem t219104_ok : checkTreeNode 11 72 14 [4,6,0,1,11,5,3,13,7,2] [] [] t219104 = true := by
  decide +kernel
def t219103 : CertTree := (.conflictDup 1 3 4 7)
theorem t219103_ok : checkTreeNode 11 72 14 [4,6,13,1,11,5,3,0,7,2] [] [] t219103 = true := by
  decide +kernel
def t219102 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219102_ok : checkTreeNode 11 72 14 [4,6,0,1,11,5,3,0,7,2] [13] [] t219102 = true := by
  decide +kernel
def t219101 : CertTree := (.conflictDup 0 4 7 10)
theorem t219101_ok : checkTreeNode 11 72 14 [4,6,11,1,0,5,3,13,7,2] [] [] t219101 = true := by
  decide +kernel
def t219100 : CertTree := (.conflictDup 0 3 4 7)
theorem t219100_ok : checkTreeNode 11 72 14 [4,6,11,1,13,5,3,0,7,2] [] [] t219100 = true := by
  decide +kernel
def t219099 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t219099_ok : checkTreeNode 11 72 14 [4,6,11,1,0,5,3,0,7,2] [13] [] t219099 = true := by
  decide +kernel
def t219098 : CertTree := (.conflictDup 3 6 7 10)
theorem t219098_ok : checkTreeNode 11 72 14 [4,7,0,1,5,13,3,9,8,2] [] [] t219098 = true := by
  decide +kernel
def t219097 : CertTree := (.conflictDup 2 5 7 10)
theorem t219097_ok : checkTreeNode 11 72 14 [4,7,13,1,5,0,3,9,8,2] [] [] t219097 = true := by
  decide +kernel
def t219096 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219096_ok : checkTreeNode 11 72 14 [4,7,0,1,5,0,3,9,8,2] [13] [] t219096 = true := by
  decide +kernel
def t219095 : CertTree := (.conflictDup 4 7 7 10)
theorem t219095_ok : checkTreeNode 11 72 14 [4,5,0,1,11,7,3,13,6,2] [] [] t219095 = true := by
  decide +kernel
def t219094 : CertTree := (.conflictDup 1 3 4 6)
theorem t219094_ok : checkTreeNode 11 72 14 [4,5,13,1,11,7,3,0,6,2] [] [] t219094 = true := by
  decide +kernel
def t219093 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t219093_ok : checkTreeNode 11 72 14 [4,5,0,1,11,7,3,0,6,2] [13] [] t219093 = true := by
  decide +kernel
def t219092 : CertTree := (.conflictDup 0 4 7 10)
theorem t219092_ok : checkTreeNode 11 72 14 [4,5,11,1,0,7,3,13,6,2] [] [] t219092 = true := by
  decide +kernel
def t219091 : CertTree := (.conflictDup 0 3 4 6)
theorem t219091_ok : checkTreeNode 11 72 14 [4,5,11,1,13,7,3,0,6,2] [] [] t219091 = true := by
  decide +kernel
def t219090 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t219090_ok : checkTreeNode 11 72 14 [4,5,11,1,0,7,3,0,6,2] [13] [] t219090 = true := by
  decide +kernel
def t219089 : CertTree := (.conflictDup 3 6 7 10)
theorem t219089_ok : checkTreeNode 11 72 14 [4,5,0,1,6,13,3,8,10,2] [] [] t219089 = true := by
  decide +kernel
def t219088 : CertTree := (.conflictDup 2 5 7 10)
theorem t219088_ok : checkTreeNode 11 72 14 [4,5,13,1,6,0,3,8,10,2] [] [] t219088 = true := by
  decide +kernel
def t219087 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219087_ok : checkTreeNode 11 72 14 [4,5,0,1,6,0,3,8,10,2] [13] [] t219087 = true := by
  decide +kernel
def t205527 : CertTree := (.branch false t219108 [(2,t219109),(7,t219110)])
theorem t205527_ok : checkTreeNode 11 72 13 [4,8,0,1,10,6,3,0,5,2] [] [] t205527 = true := by
  dsimp only [t205527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219108_ok,t219109_ok,t219110_ok]
  decide +kernel
def t205526 : CertTree := (.branch false t219105 [(4,t219106),(7,t219107)])
theorem t205526_ok : checkTreeNode 11 72 13 [4,8,10,1,0,6,3,0,5,2] [] [] t205526 = true := by
  dsimp only [t205526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219105_ok,t219106_ok,t219107_ok]
  decide +kernel
def t205525 : CertTree := (.conflictDup 3 6 6 10)
theorem t205525_ok : checkTreeNode 11 72 13 [4,6,0,1,8,12,3,11,5,2] [] [] t205525 = true := by
  decide +kernel
def t205524 : CertTree := (.conflictDup 1 3 7 10)
theorem t205524_ok : checkTreeNode 11 72 13 [4,6,12,1,8,0,3,11,5,2] [] [] t205524 = true := by
  decide +kernel
def t205523 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t205523_ok : checkTreeNode 11 72 13 [4,6,0,1,8,0,3,11,5,2] [12] [] t205523 = true := by
  decide +kernel
def t205522 : CertTree := (.conflictDup 4 6 7 10)
theorem t205522_ok : checkTreeNode 11 72 13 [4,6,0,1,8,11,3,12,5,2] [] [] t205522 = true := by
  decide +kernel
def t205521 : CertTree := (.conflictDup 0 3 4 7)
theorem t205521_ok : checkTreeNode 11 72 13 [4,6,12,1,8,11,3,0,5,2] [] [] t205521 = true := by
  decide +kernel
def t205520 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t205520_ok : checkTreeNode 11 72 13 [4,6,0,1,8,11,3,0,5,2] [12] [] t205520 = true := by
  decide +kernel
def t205519 : CertTree := (.branch false t219102 [(2,t219103),(7,t219104)])
theorem t205519_ok : checkTreeNode 11 72 13 [4,6,0,1,11,5,3,0,7,2] [] [] t205519 = true := by
  dsimp only [t205519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219102_ok,t219103_ok,t219104_ok]
  decide +kernel
def t205518 : CertTree := (.branch false t219099 [(4,t219100),(7,t219101)])
theorem t205518_ok : checkTreeNode 11 72 13 [4,6,11,1,0,5,3,0,7,2] [] [] t205518 = true := by
  dsimp only [t205518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219099_ok,t219100_ok,t219101_ok]
  decide +kernel
def t205517 : CertTree := (.conflictDup 4 6 7 10)
theorem t205517_ok : checkTreeNode 11 72 13 [4,10,0,1,5,12,3,8,7,2] [] [] t205517 = true := by
  decide +kernel
def t205516 : CertTree := (.conflictDup 2 5 6 9)
theorem t205516_ok : checkTreeNode 11 72 13 [4,10,12,1,5,0,3,8,7,2] [] [] t205516 = true := by
  decide +kernel
def t205515 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205515_ok : checkTreeNode 11 72 13 [4,10,0,1,5,0,3,8,7,2] [12] [] t205515 = true := by
  decide +kernel
def t205514 : CertTree := (.branch false t219096 [(2,t219097),(5,t219098)])
theorem t205514_ok : checkTreeNode 11 72 13 [4,7,0,1,5,0,3,9,8,2] [] [] t205514 = true := by
  dsimp only [t205514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219096_ok,t219097_ok,t219098_ok]
  decide +kernel
def t205513 : CertTree := (.conflictDup 0 3 7 9)
theorem t205513_ok : checkTreeNode 11 72 13 [4,10,5,1,0,8,3,12,7,2] [] [] t205513 = true := by
  decide +kernel
def t205512 : CertTree := (.conflictDup 0 4 4 6)
theorem t205512_ok : checkTreeNode 11 72 13 [4,10,5,1,12,8,3,0,7,2] [] [] t205512 = true := by
  decide +kernel
def t205511 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t205511_ok : checkTreeNode 11 72 13 [4,10,5,1,0,8,3,0,7,2] [12] [] t205511 = true := by
  decide +kernel
def t205510 : CertTree := (.branch false t219093 [(2,t219094),(7,t219095)])
theorem t205510_ok : checkTreeNode 11 72 13 [4,5,0,1,11,7,3,0,6,2] [] [] t205510 = true := by
  dsimp only [t205510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219093_ok,t219094_ok,t219095_ok]
  decide +kernel
def t205509 : CertTree := (.branch false t219090 [(4,t219091),(7,t219092)])
theorem t205509_ok : checkTreeNode 11 72 13 [4,5,11,1,0,7,3,0,6,2] [] [] t205509 = true := by
  dsimp only [t205509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219090_ok,t219091_ok,t219092_ok]
  decide +kernel
def t205508 : CertTree := (.conflictDup 4 7 7 10)
theorem t205508_ok : checkTreeNode 11 72 13 [4,5,0,1,6,12,3,11,8,2] [] [] t205508 = true := by
  decide +kernel
def t205507 : CertTree := (.conflictDup 0 3 7 10)
theorem t205507_ok : checkTreeNode 11 72 13 [4,5,12,1,6,0,3,11,8,2] [] [] t205507 = true := by
  decide +kernel
def t205506 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205506_ok : checkTreeNode 11 72 13 [4,5,0,1,6,0,3,11,8,2] [12] [] t205506 = true := by
  decide +kernel
def t205505 : CertTree := (.conflictDup 4 7 7 9)
theorem t205505_ok : checkTreeNode 11 72 13 [4,5,0,1,6,11,3,12,8,2] [] [] t205505 = true := by
  decide +kernel
def t205504 : CertTree := (.conflictDup 1 3 4 6)
theorem t205504_ok : checkTreeNode 11 72 13 [4,5,12,1,6,11,3,0,8,2] [] [] t205504 = true := by
  decide +kernel
def t205503 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205503_ok : checkTreeNode 11 72 13 [4,5,0,1,6,11,3,0,8,2] [12] [] t205503 = true := by
  decide +kernel
def t205502 : CertTree := (.branch false t219087 [(2,t219088),(5,t219089)])
theorem t205502_ok : checkTreeNode 11 72 13 [4,5,0,1,6,0,3,8,10,2] [] [] t205502 = true := by
  dsimp only [t205502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219087_ok,t219088_ok,t219089_ok]
  decide +kernel
def t180531 : CertTree := (.advance 0 2 t205527)
theorem t180531_ok : checkTreeNode 11 72 12 [4,8,0,1,10,6,3,0,5,2] [] [] t180531 = true := by
  dsimp only [t180531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205527_ok]
  decide +kernel
def t180530 : CertTree := (.advance 0 2 t205526)
theorem t180530_ok : checkTreeNode 11 72 12 [4,8,10,1,0,6,3,0,5,2] [] [] t180530 = true := by
  dsimp only [t180530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205526_ok]
  decide +kernel
def t180529 : CertTree := (.branch false t205523 [(2,t205524),(5,t205525)])
theorem t180529_ok : checkTreeNode 11 72 12 [4,6,0,1,8,0,3,11,5,2] [] [] t180529 = true := by
  dsimp only [t180529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205523_ok,t205524_ok,t205525_ok]
  decide +kernel
def t180528 : CertTree := (.branch false t205520 [(2,t205521),(7,t205522)])
theorem t180528_ok : checkTreeNode 11 72 12 [4,6,0,1,8,11,3,0,5,2] [] [] t180528 = true := by
  dsimp only [t180528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205520_ok,t205521_ok,t205522_ok]
  decide +kernel
def t180527 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t180527_ok : checkTreeNode 11 72 12 [4,6,11,1,8,0,3,0,5,2] [] [] t180527 = true := by
  decide +kernel
def t180526 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180526_ok : checkTreeNode 11 72 12 [4,6,0,1,8,0,3,0,5,2] [11] [] t180526 = true := by
  decide +kernel
def t180525 : CertTree := (.conflictDup 0 3 7 10)
theorem t180525_ok : checkTreeNode 11 72 12 [4,6,8,1,0,0,3,11,5,2] [] [] t180525 = true := by
  decide +kernel
def t180524 : CertTree := (.conflictDup 1 3 5 7)
theorem t180524_ok : checkTreeNode 11 72 12 [4,6,8,1,0,11,3,0,5,2] [] [] t180524 = true := by
  decide +kernel
def t180523 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t180523_ok : checkTreeNode 11 72 12 [4,6,8,1,11,0,3,0,5,2] [] [] t180523 = true := by
  decide +kernel
def t180522 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t180522_ok : checkTreeNode 11 72 12 [4,6,8,1,0,0,3,0,5,2] [11] [] t180522 = true := by
  decide +kernel
def t180521 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t180521_ok : checkTreeNode 11 72 12 [4,6,0,1,0,5,3,11,7,2] [] [] t180521 = true := by
  decide +kernel
def t180520 : CertTree := (.advance 3 5 t205519)
theorem t180520_ok : checkTreeNode 11 72 12 [4,6,0,1,11,5,3,0,7,2] [] [] t180520 = true := by
  dsimp only [t180520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205519_ok]
  decide +kernel
def t180519 : CertTree := (.advance 2 4 t205518)
theorem t180519_ok : checkTreeNode 11 72 12 [4,6,11,1,0,5,3,0,7,2] [] [] t180519 = true := by
  dsimp only [t180519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205518_ok]
  decide +kernel
def t180518 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180518_ok : checkTreeNode 11 72 12 [4,6,0,1,0,5,3,0,7,2] [11] [] t180518 = true := by
  decide +kernel
def t180517 : CertTree := (.branch false t205515 [(2,t205516),(5,t205517)])
theorem t180517_ok : checkTreeNode 11 72 12 [4,10,0,1,5,0,3,8,7,2] [] [] t180517 = true := by
  dsimp only [t180517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205515_ok,t205516_ok,t205517_ok]
  decide +kernel
def t180516 : CertTree := (.conflictDup 4 7 7 10)
theorem t180516_ok : checkTreeNode 11 72 12 [4,8,0,1,5,11,3,10,7,2] [] [] t180516 = true := by
  decide +kernel
def t180515 : CertTree := (.conflictDup 1 3 7 10)
theorem t180515_ok : checkTreeNode 11 72 12 [4,8,11,1,5,0,3,10,7,2] [] [] t180515 = true := by
  decide +kernel
def t180514 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180514_ok : checkTreeNode 11 72 12 [4,8,0,1,5,0,3,10,7,2] [11] [] t180514 = true := by
  decide +kernel
def t180513 : CertTree := (.advance 6 8 t205514)
theorem t180513_ok : checkTreeNode 11 72 12 [4,7,0,1,5,0,3,9,8,2] [] [] t180513 = true := by
  dsimp only [t180513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205514_ok]
  decide +kernel
def t180512 : CertTree := (.branch false t205511 [(4,t205512),(7,t205513)])
theorem t180512_ok : checkTreeNode 11 72 12 [4,10,5,1,0,8,3,0,7,2] [] [] t180512 = true := by
  dsimp only [t180512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205511_ok,t205512_ok,t205513_ok]
  decide +kernel
def t180511 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t180511_ok : checkTreeNode 11 72 12 [4,5,0,1,0,7,3,11,6,2] [] [] t180511 = true := by
  decide +kernel
def t180510 : CertTree := (.advance 3 5 t205510)
theorem t180510_ok : checkTreeNode 11 72 12 [4,5,0,1,11,7,3,0,6,2] [] [] t180510 = true := by
  dsimp only [t180510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205510_ok]
  decide +kernel
def t180509 : CertTree := (.advance 2 4 t205509)
theorem t180509_ok : checkTreeNode 11 72 12 [4,5,11,1,0,7,3,0,6,2] [] [] t180509 = true := by
  dsimp only [t180509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205509_ok]
  decide +kernel
def t180508 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180508_ok : checkTreeNode 11 72 12 [4,5,0,1,0,7,3,0,6,2] [11] [] t180508 = true := by
  decide +kernel
def t180507 : CertTree := (.branch false t205506 [(2,t205507),(5,t205508)])
theorem t180507_ok : checkTreeNode 11 72 12 [4,5,0,1,6,0,3,11,8,2] [] [] t180507 = true := by
  dsimp only [t180507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205506_ok,t205507_ok,t205508_ok]
  decide +kernel
def t180506 : CertTree := (.branch false t205503 [(2,t205504),(7,t205505)])
theorem t180506_ok : checkTreeNode 11 72 12 [4,5,0,1,6,11,3,0,8,2] [] [] t180506 = true := by
  dsimp only [t180506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205503_ok,t205504_ok,t205505_ok]
  decide +kernel
def t180505 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t180505_ok : checkTreeNode 11 72 12 [4,5,11,1,6,0,3,0,8,2] [] [] t180505 = true := by
  decide +kernel
def t180504 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180504_ok : checkTreeNode 11 72 12 [4,5,0,1,6,0,3,0,8,2] [11] [] t180504 = true := by
  decide +kernel
def t180503 : CertTree := (.advance 8 10 t205502)
theorem t180503_ok : checkTreeNode 11 72 12 [4,5,0,1,6,0,3,8,10,2] [] [] t180503 = true := by
  dsimp only [t180503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205502_ok]
  decide +kernel
def t146872 : CertTree := (.dual 11 [(1,p 0x1e39482c418820c2),(1,p 0xd18a41220c4)] [])
theorem t146872_ok : checkTreeNode 11 72 11 [4,8,0,1,0,6,3,10,5,2] [] [] t146872 = true := by
  decide +kernel
def t146871 : CertTree := (.advance 3 5 t180531)
theorem t146871_ok : checkTreeNode 11 72 11 [4,8,0,1,10,6,3,0,5,2] [] [] t146871 = true := by
  dsimp only [t146871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180531_ok]
  decide +kernel
def t146870 : CertTree := (.advance 2 4 t180530)
theorem t146870_ok : checkTreeNode 11 72 11 [4,8,10,1,0,6,3,0,5,2] [] [] t146870 = true := by
  dsimp only [t146870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180530_ok]
  decide +kernel
def t146869 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t146869_ok : checkTreeNode 11 72 11 [4,8,0,1,0,6,3,0,5,2] [10] [] t146869 = true := by
  decide +kernel
def t146868 : CertTree := (.branch false t180526 [(2,t180527),(5,t180528),(7,t180529)])
theorem t146868_ok : checkTreeNode 11 72 11 [4,6,0,1,8,0,3,0,5,2] [] [] t146868 = true := by
  dsimp only [t146868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180526_ok,t180527_ok,t180528_ok,t180529_ok]
  decide +kernel
def t146867 : CertTree := (.branch false t180522 [(4,t180523),(5,t180524),(7,t180525)])
theorem t146867_ok : checkTreeNode 11 72 11 [4,6,8,1,0,0,3,0,5,2] [] [] t146867 = true := by
  dsimp only [t146867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180522_ok,t180523_ok,t180524_ok,t180525_ok]
  decide +kernel
def t146866 : CertTree := (.branch false t180518 [(2,t180519),(4,t180520),(7,t180521)])
theorem t146866_ok : checkTreeNode 11 72 11 [4,6,0,1,0,5,3,0,7,2] [] [] t146866 = true := by
  dsimp only [t146866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180518_ok,t180519_ok,t180520_ok,t180521_ok]
  decide +kernel
def t146865 : CertTree := (.conflictDup 4 6 7 9)
theorem t146865_ok : checkTreeNode 11 72 11 [4,0,0,1,5,10,3,8,7,2] [] [] t146865 = true := by
  decide +kernel
def t146864 : CertTree := (.conflictDup 2 4 6 8)
theorem t146864_ok : checkTreeNode 11 72 11 [4,0,10,1,5,0,3,8,7,2] [] [] t146864 = true := by
  decide +kernel
def t146863 : CertTree := (.advance 6 8 t180517)
theorem t146863_ok : checkTreeNode 11 72 11 [4,10,0,1,5,0,3,8,7,2] [] [] t146863 = true := by
  dsimp only [t146863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180517_ok]
  decide +kernel
def t146862 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t146862_ok : checkTreeNode 11 72 11 [4,0,0,1,5,0,3,8,7,2] [10] [] t146862 = true := by
  decide +kernel
def t146861 : CertTree := (.branch false t180514 [(2,t180515),(5,t180516)])
theorem t146861_ok : checkTreeNode 11 72 11 [4,8,0,1,5,0,3,10,7,2] [] [] t146861 = true := by
  dsimp only [t146861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180514_ok,t180515_ok,t180516_ok]
  decide +kernel
def t146860 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c718830c2)] [])
theorem t146860_ok : checkTreeNode 11 72 11 [4,8,0,1,5,10,3,0,7,2] [] [] t146860 = true := by
  decide +kernel
def t146859 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t146859_ok : checkTreeNode 11 72 11 [4,8,10,1,5,0,3,0,7,2] [] [] t146859 = true := by
  decide +kernel
def t146858 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146858_ok : checkTreeNode 11 72 11 [4,8,0,1,5,0,3,0,7,2] [10] [] t146858 = true := by
  decide +kernel
def t146857 : CertTree := (.advance 0 2 t180513)
theorem t146857_ok : checkTreeNode 11 72 11 [4,7,0,1,5,0,3,9,8,2] [] [] t146857 = true := by
  dsimp only [t146857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180513_ok]
  decide +kernel
def t146856 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t146856_ok : checkTreeNode 11 72 11 [4,0,5,1,0,8,3,10,7,2] [] [] t146856 = true := by
  decide +kernel
def t146855 : CertTree := (.conflictDup 3 5 5 7)
theorem t146855_ok : checkTreeNode 11 72 11 [4,0,5,1,10,8,3,0,7,2] [] [] t146855 = true := by
  decide +kernel
def t146854 : CertTree := (.advance 5 7 t180512)
theorem t146854_ok : checkTreeNode 11 72 11 [4,10,5,1,0,8,3,0,7,2] [] [] t146854 = true := by
  dsimp only [t146854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180512_ok]
  decide +kernel
def t146853 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146853_ok : checkTreeNode 11 72 11 [4,0,5,1,0,8,3,0,7,2] [10] [] t146853 = true := by
  decide +kernel
def t146852 : CertTree := (.branch false t180508 [(2,t180509),(4,t180510),(7,t180511)])
theorem t146852_ok : checkTreeNode 11 72 11 [4,5,0,1,0,7,3,0,6,2] [] [] t146852 = true := by
  dsimp only [t146852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180508_ok,t180509_ok,t180510_ok,t180511_ok]
  decide +kernel
def t146851 : CertTree := (.branch false t180504 [(2,t180505),(5,t180506),(7,t180507)])
theorem t146851_ok : checkTreeNode 11 72 11 [4,5,0,1,6,0,3,0,8,2] [] [] t146851 = true := by
  dsimp only [t146851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180504_ok,t180505_ok,t180506_ok,t180507_ok]
  decide +kernel
def t146850 : CertTree := (.advance 6 8 t180503)
theorem t146850_ok : checkTreeNode 11 72 11 [4,5,0,1,6,0,3,8,10,2] [] [] t146850 = true := by
  dsimp only [t146850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180503_ok]
  decide +kernel
def t146849 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2),(2,p 0x5252)] [])
theorem t146849_ok : checkTreeNode 11 72 11 [4,5,0,1,6,10,3,8,0,2] [] [] t146849 = true := by
  decide +kernel
def t146848 : CertTree := (.conflictDup 2 4 6 8)
theorem t146848_ok : checkTreeNode 11 72 11 [4,5,10,1,6,0,3,8,0,2] [] [] t146848 = true := by
  decide +kernel
def t146847 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t146847_ok : checkTreeNode 11 72 11 [4,5,0,1,6,0,3,8,0,2] [10] [] t146847 = true := by
  decide +kernel
def t107648 : CertTree := (.branch false t146869 [(2,t146870),(4,t146871),(7,t146872)])
theorem t107648_ok : checkTreeNode 11 72 10 [4,8,0,1,0,6,3,0,5,2] [] [] t107648 = true := by
  dsimp only [t107648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146869_ok,t146870_ok,t146871_ok,t146872_ok]
  decide +kernel
def t107647 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107647_ok : checkTreeNode 11 72 10 [4,6,0,1,0,8,3,9,5,2] [] [] t107647 = true := by
  decide +kernel
def t107646 : CertTree := (.conflictDup 0 2 3 5)
theorem t107646_ok : checkTreeNode 11 72 10 [4,6,0,1,9,8,3,0,5,2] [] [] t107646 = true := by
  decide +kernel
def t107645 : CertTree := (.conflictDup 0 2 2 4)
theorem t107645_ok : checkTreeNode 11 72 10 [4,6,9,1,0,8,3,0,5,2] [] [] t107645 = true := by
  decide +kernel
def t107644 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107644_ok : checkTreeNode 11 72 10 [4,6,0,1,0,8,3,0,5,2] [9] [] t107644 = true := by
  decide +kernel
def t107643 : CertTree := (.advance 0 2 t146868)
theorem t107643_ok : checkTreeNode 11 72 10 [4,6,0,1,8,0,3,0,5,2] [] [] t107643 = true := by
  dsimp only [t107643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146868_ok]
  decide +kernel
def t107642 : CertTree := (.advance 0 2 t146867)
theorem t107642_ok : checkTreeNode 11 72 10 [4,6,8,1,0,0,3,0,5,2] [] [] t107642 = true := by
  dsimp only [t107642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146867_ok]
  decide +kernel
def t107641 : CertTree := (.advance 0 2 t146866)
theorem t107641_ok : checkTreeNode 11 72 10 [4,6,0,1,0,5,3,0,7,2] [] [] t107641 = true := by
  dsimp only [t107641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146866_ok]
  decide +kernel
def t107640 : CertTree := (.branch false t146862 [(1,t146863),(2,t146864),(5,t146865)])
theorem t107640_ok : checkTreeNode 11 72 10 [4,0,0,1,5,0,3,8,7,2] [] [] t107640 = true := by
  dsimp only [t107640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146862_ok,t146863_ok,t146864_ok,t146865_ok]
  decide +kernel
def t107639 : CertTree := (.branch false t146858 [(2,t146859),(5,t146860),(7,t146861)])
theorem t107639_ok : checkTreeNode 11 72 10 [4,8,0,1,5,0,3,0,7,2] [] [] t107639 = true := by
  dsimp only [t107639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146858_ok,t146859_ok,t146860_ok,t146861_ok]
  decide +kernel
def t107638 : CertTree := (.advance 8 10 t146857)
theorem t107638_ok : checkTreeNode 11 72 10 [4,7,0,1,5,0,3,9,8,2] [] [] t107638 = true := by
  dsimp only [t107638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146857_ok]
  decide +kernel
def t107637 : CertTree := (.dual 16 [(1,p 0x15290714830a41452083c718830c2),(1,p 0x842020c6)] [])
theorem t107637_ok : checkTreeNode 11 72 10 [4,7,0,1,5,9,3,0,8,2] [] [] t107637 = true := by
  decide +kernel
def t107636 : CertTree := (.conflictDup 2 4 8 10)
theorem t107636_ok : checkTreeNode 11 72 10 [4,7,9,1,5,0,3,0,8,2] [] [] t107636 = true := by
  decide +kernel
def t107635 : CertTree := (.dual 42 [(1,p 0x2a520e54a31451883c618828c2),(3,p 0x2a520e447314398834518828c2)] [])
theorem t107635_ok : checkTreeNode 11 72 10 [4,7,0,1,5,0,3,0,8,2] [9] [] t107635 = true := by
  decide +kernel
def t107634 : CertTree := (.branch false t146853 [(1,t146854),(4,t146855),(7,t146856)])
theorem t107634_ok : checkTreeNode 11 72 10 [4,0,5,1,0,8,3,0,7,2] [] [] t107634 = true := by
  dsimp only [t107634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146853_ok,t146854_ok,t146855_ok,t146856_ok]
  decide +kernel
def t107633 : CertTree := (.advance 5 7 t146852)
theorem t107633_ok : checkTreeNode 11 72 10 [4,5,0,1,0,7,3,0,6,2] [] [] t107633 = true := by
  dsimp only [t107633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146852_ok]
  decide +kernel
def t107632 : CertTree := (.advance 8 10 t146851)
theorem t107632_ok : checkTreeNode 11 72 10 [4,5,0,1,6,0,3,0,8,2] [] [] t107632 = true := by
  dsimp only [t107632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146851_ok]
  decide +kernel
def t107631 : CertTree := (.branch false t146847 [(2,t146848),(5,t146849),(8,t146850)])
theorem t107631_ok : checkTreeNode 11 72 10 [4,5,0,1,6,0,3,8,0,2] [] [] t107631 = true := by
  dsimp only [t107631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146847_ok,t146848_ok,t146849_ok,t146850_ok]
  decide +kernel
def t68252 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082),(2,p 0x1084)] [])
theorem t68252_ok : checkTreeNode 11 72 9 [4,0,0,1,0,6,3,8,5,2] [] [] t68252 = true := by
  decide +kernel
def t68251 : CertTree := (.conflictDup 3 5 5 7)
theorem t68251_ok : checkTreeNode 11 72 9 [4,0,0,1,8,6,3,0,5,2] [] [] t68251 = true := by
  decide +kernel
def t68250 : CertTree := (.conflictDup 2 4 5 7)
theorem t68250_ok : checkTreeNode 11 72 9 [4,0,8,1,0,6,3,0,5,2] [] [] t68250 = true := by
  decide +kernel
def t68249 : CertTree := (.advance 5 7 t107648)
theorem t68249_ok : checkTreeNode 11 72 9 [4,8,0,1,0,6,3,0,5,2] [] [] t68249 = true := by
  dsimp only [t68249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107648_ok]
  decide +kernel
def t68248 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t68248_ok : checkTreeNode 11 72 9 [4,0,0,1,0,6,3,0,5,2] [8] [] t68248 = true := by
  decide +kernel
def t68247 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t68247_ok : checkTreeNode 11 72 9 [4,6,0,1,0,0,3,8,5,2] [] [] t68247 = true := by
  decide +kernel
def t68246 : CertTree := (.branch false t107644 [(2,t107645),(4,t107646),(7,t107647)])
theorem t68246_ok : checkTreeNode 11 72 9 [4,6,0,1,0,8,3,0,5,2] [] [] t68246 = true := by
  dsimp only [t68246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107644_ok,t107645_ok,t107646_ok,t107647_ok]
  decide +kernel
def t68245 : CertTree := (.advance 3 5 t107643)
theorem t68245_ok : checkTreeNode 11 72 9 [4,6,0,1,8,0,3,0,5,2] [] [] t68245 = true := by
  dsimp only [t68245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107643_ok]
  decide +kernel
def t68244 : CertTree := (.advance 2 4 t107642)
theorem t68244_ok : checkTreeNode 11 72 9 [4,6,8,1,0,0,3,0,5,2] [] [] t68244 = true := by
  dsimp only [t68244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107642_ok]
  decide +kernel
def t68243 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t68243_ok : checkTreeNode 11 72 9 [4,6,0,1,0,0,3,0,5,2] [8] [] t68243 = true := by
  decide +kernel
def t68242 : CertTree := (.advance 8 10 t107641)
theorem t68242_ok : checkTreeNode 11 72 9 [4,6,0,1,0,5,3,0,7,2] [] [] t68242 = true := by
  dsimp only [t68242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107641_ok]
  decide +kernel
def t68241 : CertTree := (.advance 8 10 t107640)
theorem t68241_ok : checkTreeNode 11 72 9 [4,0,0,1,5,0,3,8,7,2] [] [] t68241 = true := by
  dsimp only [t68241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107640_ok]
  decide +kernel
def t68240 : CertTree := (.dual 137 [(7,p 0x2a520e290614828a41079a3082),(2,p 0x54841c69a2882),(8,p 0xa42058a1082)] [])
theorem t68240_ok : checkTreeNode 11 72 9 [4,0,0,1,5,8,3,0,7,2] [] [] t68240 = true := by
  decide +kernel
def t68239 : CertTree := (.conflictDup 2 4 8 10)
theorem t68239_ok : checkTreeNode 11 72 9 [4,0,8,1,5,0,3,0,7,2] [] [] t68239 = true := by
  decide +kernel
def t68238 : CertTree := (.advance 8 10 t107639)
theorem t68238_ok : checkTreeNode 11 72 9 [4,8,0,1,5,0,3,0,7,2] [] [] t68238 = true := by
  dsimp only [t68238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107639_ok]
  decide +kernel
def t68237 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t68237_ok : checkTreeNode 11 72 9 [4,0,0,1,5,0,3,0,7,2] [8] [] t68237 = true := by
  decide +kernel
def t68236 : CertTree := (.branch false t107635 [(2,t107636),(5,t107637),(7,t107638)])
theorem t68236_ok : checkTreeNode 11 72 9 [4,7,0,1,5,0,3,0,8,2] [] [] t68236 = true := by
  dsimp only [t68236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107635_ok,t107636_ok,t107637_ok,t107638_ok]
  decide +kernel
def t68235 : CertTree := (.conflictDup 0 2 6 8)
theorem t68235_ok : checkTreeNode 11 72 9 [4,7,0,1,5,0,3,8,0,2] [] [] t68235 = true := by
  decide +kernel
def t68234 : CertTree := (.conflictDup 0 2 5 7)
theorem t68234_ok : checkTreeNode 11 72 9 [4,7,0,1,5,8,3,0,0,2] [] [] t68234 = true := by
  decide +kernel
def t68233 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c73143988),(666,p 0xaaa520e4473143988),(1334,p 0x4a52)] [])
theorem t68233_ok : checkTreeNode 11 72 9 [4,7,8,1,5,0,3,0,0,2] [] [] t68233 = true := by
  decide +kernel
def t68232 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t68232_ok : checkTreeNode 11 72 9 [4,7,0,1,5,0,3,0,0,2] [8] [] t68232 = true := by
  decide +kernel
def t68231 : CertTree := (.dual 10000 [(263,p 0xaa241481ca3162882),(1316,p 0x89a314814a3122082)] [])
theorem t68231_ok : checkTreeNode 11 72 9 [4,0,5,1,0,0,3,8,7,2] [] [] t68231 = true := by
  decide +kernel
def t68230 : CertTree := (.advance 8 10 t107634)
theorem t68230_ok : checkTreeNode 11 72 9 [4,0,5,1,0,8,3,0,7,2] [] [] t68230 = true := by
  dsimp only [t68230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107634_ok]
  decide +kernel
def t68229 : CertTree := (.conflictDup 3 5 8 10)
theorem t68229_ok : checkTreeNode 11 72 9 [4,0,5,1,8,0,3,0,7,2] [] [] t68229 = true := by
  decide +kernel
def t68228 : CertTree := (.dual 5 [(1,p 0x990838f2c52902946),(1,p 0x44841c7962948),(1,p 0x318c)] [])
theorem t68228_ok : checkTreeNode 11 72 9 [4,8,5,1,0,0,3,0,7,2] [] [] t68228 = true := by
  decide +kernel
def t68227 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t68227_ok : checkTreeNode 11 72 9 [4,0,5,1,0,0,3,0,7,2] [8] [] t68227 = true := by
  decide +kernel
def t68226 : CertTree := (.conflictDup 5 7 8 10)
theorem t68226_ok : checkTreeNode 11 72 9 [4,0,5,1,0,7,3,0,8,2] [] [] t68226 = true := by
  decide +kernel
def t68225 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e29261e394818a3122082),(1111,p 0x2a525025271a314814a3122082)] [])
theorem t68225_ok : checkTreeNode 11 72 9 [4,0,5,1,0,7,3,8,0,2] [] [] t68225 = true := by
  decide +kernel
def t68224 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t68224_ok : checkTreeNode 11 72 9 [4,0,5,1,8,7,3,0,0,2] [] [] t68224 = true := by
  decide +kernel
def t68223 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t68223_ok : checkTreeNode 11 72 9 [4,8,5,1,0,7,3,0,0,2] [] [] t68223 = true := by
  decide +kernel
def t68222 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t68222_ok : checkTreeNode 11 72 9 [4,0,5,1,0,7,3,0,0,2] [8] [] t68222 = true := by
  decide +kernel
def t68221 : CertTree := (.advance 0 2 t107633)
theorem t68221_ok : checkTreeNode 11 72 9 [4,5,0,1,0,7,3,0,6,2] [] [] t68221 = true := by
  dsimp only [t68221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107633_ok]
  decide +kernel
def t68220 : CertTree := (.advance 0 2 t107632)
theorem t68220_ok : checkTreeNode 11 72 9 [4,5,0,1,6,0,3,0,8,2] [] [] t68220 = true := by
  dsimp only [t68220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107632_ok]
  decide +kernel
def t68219 : CertTree := (.advance 0 2 t107631)
theorem t68219_ok : checkTreeNode 11 72 9 [4,5,0,1,6,0,3,8,0,2] [] [] t68219 = true := by
  dsimp only [t68219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107631_ok]
  decide +kernel
def t68218 : CertTree := (.dual 10005 [(580,p 0x555290714830a41452083c718830c2),(145,p 0x555290710830841442083c618830c2),(2174,p 0x4a52)] [])
theorem t68218_ok : checkTreeNode 11 72 9 [4,5,0,1,6,8,3,0,0,2] [] [] t68218 = true := by
  decide +kernel
def t68217 : CertTree := (.conflictDup 0 2 2 4)
theorem t68217_ok : checkTreeNode 11 72 9 [4,5,8,1,6,0,3,0,0,2] [] [] t68217 = true := by
  decide +kernel
def t68216 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t68216_ok : checkTreeNode 11 72 9 [4,5,0,1,6,0,3,0,0,2] [8] [] t68216 = true := by
  decide +kernel
def t36659 : CertTree := (.branch false t68248 [(1,t68249),(2,t68250),(4,t68251),(7,t68252)])
theorem t36659_ok : checkTreeNode 11 72 8 [4,0,0,1,0,6,3,0,5,2] [] [] t36659 = true := by
  dsimp only [t36659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68248_ok,t68249_ok,t68250_ok,t68251_ok,t68252_ok]
  decide +kernel
def t36658 : CertTree := (.branch false t68243 [(2,t68244),(4,t68245),(5,t68246),(7,t68247)])
theorem t36658_ok : checkTreeNode 11 72 8 [4,6,0,1,0,0,3,0,5,2] [] [] t36658 = true := by
  dsimp only [t36658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68243_ok,t68244_ok,t68245_ok,t68246_ok,t68247_ok]
  decide +kernel
def t36657 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t36657_ok : checkTreeNode 11 72 8 [4,6,0,1,0,0,3,5,7,2] [] [] t36657 = true := by
  decide +kernel
def t36656 : CertTree := (.conflictDup 0 2 5 7)
theorem t36656_ok : checkTreeNode 11 72 8 [4,6,0,1,0,7,3,5,0,2] [] [] t36656 = true := by
  decide +kernel
def t36655 : CertTree := (.conflictDup 3 5 6 8)
theorem t36655_ok : checkTreeNode 11 72 8 [4,6,0,1,7,0,3,5,0,2] [] [] t36655 = true := by
  decide +kernel
def t36654 : CertTree := (.conflictDup 2 4 6 8)
theorem t36654_ok : checkTreeNode 11 72 8 [4,6,7,1,0,0,3,5,0,2] [] [] t36654 = true := by
  decide +kernel
def t36653 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t36653_ok : checkTreeNode 11 72 8 [4,6,0,1,0,0,3,5,0,2] [7] [] t36653 = true := by
  decide +kernel
def t36652 : CertTree := (.advance 5 7 t68242)
theorem t36652_ok : checkTreeNode 11 72 8 [4,6,0,1,0,5,3,0,7,2] [] [] t36652 = true := by
  dsimp only [t36652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68242_ok]
  decide +kernel
def t36651 : CertTree := (.conflictDup 0 2 6 8)
theorem t36651_ok : checkTreeNode 11 72 8 [4,6,0,1,0,5,3,7,0,2] [] [] t36651 = true := by
  decide +kernel
def t36650 : CertTree := (.conflictDup 3 5 5 7)
theorem t36650_ok : checkTreeNode 11 72 8 [4,6,0,1,7,5,3,0,0,2] [] [] t36650 = true := by
  decide +kernel
def t36649 : CertTree := (.conflictDup 2 4 5 7)
theorem t36649_ok : checkTreeNode 11 72 8 [4,6,7,1,0,5,3,0,0,2] [] [] t36649 = true := by
  decide +kernel
def t36648 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t36648_ok : checkTreeNode 11 72 8 [4,6,0,1,0,5,3,0,0,2] [7] [] t36648 = true := by
  decide +kernel
def t36647 : CertTree := (.branch false t68237 [(1,t68238),(2,t68239),(5,t68240),(7,t68241)])
theorem t36647_ok : checkTreeNode 11 72 8 [4,0,0,1,5,0,3,0,7,2] [] [] t36647 = true := by
  dsimp only [t36647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68237_ok,t68238_ok,t68239_ok,t68240_ok,t68241_ok]
  decide +kernel
def t36646 : CertTree := (.dual 9 [(1,p 0xa94940a49c89062883105962882),(1,p 0xa4a41084)] [])
theorem t36646_ok : checkTreeNode 11 72 8 [4,0,0,1,5,0,3,7,0,2] [] [] t36646 = true := by
  decide +kernel
def t36645 : CertTree := (.dual 10 [(1,p 0x55529071483084146962882),(1,p 0x29290a1082)] [])
theorem t36645_ok : checkTreeNode 11 72 8 [4,0,0,1,5,7,3,0,0,2] [] [] t36645 = true := by
  decide +kernel
def t36644 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t36644_ok : checkTreeNode 11 72 8 [4,0,7,1,5,0,3,0,0,2] [] [] t36644 = true := by
  decide +kernel
def t36643 : CertTree := (.branch false t68232 [(2,t68233),(5,t68234),(7,t68235),(8,t68236)])
theorem t36643_ok : checkTreeNode 11 72 8 [4,7,0,1,5,0,3,0,0,2] [] [] t36643 = true := by
  dsimp only [t36643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68232_ok,t68233_ok,t68234_ok,t68235_ok,t68236_ok]
  decide +kernel
def t36642 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873106962882),(2,p 0x1554a41c88e62863105922082),(2,p 0x2a52103c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t36642_ok : checkTreeNode 11 72 8 [4,0,0,1,5,0,3,0,0,2] [7] [] t36642 = true := by
  decide +kernel
def t36641 : CertTree := (.branch false t68227 [(1,t68228),(4,t68229),(5,t68230),(7,t68231)])
theorem t36641_ok : checkTreeNode 11 72 8 [4,0,5,1,0,0,3,0,7,2] [] [] t36641 = true := by
  dsimp only [t36641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68227_ok,t68228_ok,t68229_ok,t68230_ok,t68231_ok]
  decide +kernel
def t36640 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t36640_ok : checkTreeNode 11 72 8 [4,0,5,1,0,0,3,7,0,2] [] [] t36640 = true := by
  decide +kernel
def t36639 : CertTree := (.branch false t68222 [(1,t68223),(4,t68224),(7,t68225),(8,t68226)])
theorem t36639_ok : checkTreeNode 11 72 8 [4,0,5,1,0,7,3,0,0,2] [] [] t36639 = true := by
  dsimp only [t36639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68222_ok,t68223_ok,t68224_ok,t68225_ok,t68226_ok]
  decide +kernel
def t36638 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t36638_ok : checkTreeNode 11 72 8 [4,0,5,1,7,0,3,0,0,2] [] [] t36638 = true := by
  decide +kernel
def t36637 : CertTree := (.dual 8 [(1,p 0x2aa9483913c62902946),(1,p 0x5484207962948)] [])
theorem t36637_ok : checkTreeNode 11 72 8 [4,7,5,1,0,0,3,0,0,2] [] [] t36637 = true := by
  decide +kernel
def t36636 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t36636_ok : checkTreeNode 11 72 8 [4,0,5,1,0,0,3,0,0,2] [7] [] t36636 = true := by
  decide +kernel
def t36635 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t36635_ok : checkTreeNode 11 72 8 [4,5,0,1,0,0,3,7,6,2] [] [] t36635 = true := by
  decide +kernel
def t36634 : CertTree := (.advance 8 10 t68221)
theorem t36634_ok : checkTreeNode 11 72 8 [4,5,0,1,0,7,3,0,6,2] [] [] t36634 = true := by
  dsimp only [t36634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68221_ok]
  decide +kernel
def t36633 : CertTree := (.conflictDup 3 5 8 10)
theorem t36633_ok : checkTreeNode 11 72 8 [4,5,0,1,7,0,3,0,6,2] [] [] t36633 = true := by
  decide +kernel
def t36632 : CertTree := (.conflictDup 2 4 8 10)
theorem t36632_ok : checkTreeNode 11 72 8 [4,5,7,1,0,0,3,0,6,2] [] [] t36632 = true := by
  decide +kernel
def t36631 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t36631_ok : checkTreeNode 11 72 8 [4,5,0,1,0,0,3,0,6,2] [7] [] t36631 = true := by
  decide +kernel
def t36630 : CertTree := (.branch false t68216 [(2,t68217),(5,t68218),(7,t68219),(8,t68220)])
theorem t36630_ok : checkTreeNode 11 72 8 [4,5,0,1,6,0,3,0,0,2] [] [] t36630 = true := by
  dsimp only [t36630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68216_ok,t68217_ok,t68218_ok,t68219_ok,t68220_ok]
  decide +kernel
def t17048 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t17048_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,3,6,5,2] [] [] t17048 = true := by
  decide +kernel
def t17047 : CertTree := (.advance 8 10 t36659)
theorem t17047_ok : checkTreeNode 11 72 7 [4,0,0,1,0,6,3,0,5,2] [] [] t17047 = true := by
  dsimp only [t17047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36659_ok]
  decide +kernel
def t17046 : CertTree := (.conflictDup 3 5 8 10)
theorem t17046_ok : checkTreeNode 11 72 7 [4,0,0,1,6,0,3,0,5,2] [] [] t17046 = true := by
  decide +kernel
def t17045 : CertTree := (.conflictDup 2 4 8 10)
theorem t17045_ok : checkTreeNode 11 72 7 [4,0,6,1,0,0,3,0,5,2] [] [] t17045 = true := by
  decide +kernel
def t17044 : CertTree := (.advance 8 10 t36658)
theorem t17044_ok : checkTreeNode 11 72 7 [4,6,0,1,0,0,3,0,5,2] [] [] t17044 = true := by
  dsimp only [t17044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36658_ok]
  decide +kernel
def t17043 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t17043_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,3,0,5,2] [6] [] t17043 = true := by
  decide +kernel
def t17042 : CertTree := (.conflictDup 6 8 8 10)
theorem t17042_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,3,5,6,2] [] [] t17042 = true := by
  decide +kernel
def t17041 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c4482906922082),(833,p 0xa94940a49c524c3c72905922082),(417,p 0x48a1082)] [])
theorem t17041_ok : checkTreeNode 11 72 7 [4,0,0,1,0,6,3,5,0,2] [] [] t17041 = true := by
  decide +kernel
def t17040 : CertTree := (.dual 9997 [(588,p 0xa94940a49c99062883105962882),(588,p 0xa94940a49c88e62873105962082),(1177,p 0x94a41084),(1176,p 0x4a52)] [])
theorem t17040_ok : checkTreeNode 11 72 7 [4,0,0,1,6,0,3,5,0,2] [] [] t17040 = true := by
  decide +kernel
def t17039 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t17039_ok : checkTreeNode 11 72 7 [4,0,6,1,0,0,3,5,0,2] [] [] t17039 = true := by
  decide +kernel
def t17038 : CertTree := (.branch false t36653 [(2,t36654),(4,t36655),(5,t36656),(8,t36657)])
theorem t17038_ok : checkTreeNode 11 72 7 [4,6,0,1,0,0,3,5,0,2] [] [] t17038 = true := by
  dsimp only [t17038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36653_ok,t36654_ok,t36655_ok,t36656_ok,t36657_ok]
  decide +kernel
def t17037 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t17037_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,3,5,0,2] [6] [] t17037 = true := by
  decide +kernel
def t17036 : CertTree := (.conflictDup 5 7 8 10)
theorem t17036_ok : checkTreeNode 11 72 7 [4,0,0,1,0,5,3,0,6,2] [] [] t17036 = true := by
  decide +kernel
def t17035 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c4482906922082),(833,p 0xa94940a49c524c3c72905922082),(417,p 0x48a1082)] [])
theorem t17035_ok : checkTreeNode 11 72 7 [4,0,0,1,0,5,3,6,0,2] [] [] t17035 = true := by
  decide +kernel
def t17034 : CertTree := (.dual 10000 [(312,p 0xaaa520e290612828941079a3082),(313,p 0xaaa520e250610828841069a3082),(938,p 0x54942048a1082),(156,p 0x54842048a1082),(781,p 0x1521080a1082)] [])
theorem t17034_ok : checkTreeNode 11 72 7 [4,0,0,1,6,5,3,0,0,2] [] [] t17034 = true := by
  decide +kernel
def t17033 : CertTree := (.dual 10000 [(556,p 0xaaa520e29061e39481ca3162082),(555,p 0xaaa520e29061e394818a3122082),(556,p 0xa4a41084),(2222,p 0x1084)] [])
theorem t17033_ok : checkTreeNode 11 72 7 [4,0,6,1,0,5,3,0,0,2] [] [] t17033 = true := by
  decide +kernel
def t17032 : CertTree := (.branch false t36648 [(2,t36649),(4,t36650),(7,t36651),(8,t36652)])
theorem t17032_ok : checkTreeNode 11 72 7 [4,6,0,1,0,5,3,0,0,2] [] [] t17032 = true := by
  dsimp only [t17032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36648_ok,t36649_ok,t36650_ok,t36651_ok,t36652_ok]
  decide +kernel
def t17031 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t17031_ok : checkTreeNode 11 72 7 [4,0,0,1,0,5,3,0,0,2] [6] [] t17031 = true := by
  decide +kernel
def t17030 : CertTree := (.branch false t36642 [(1,t36643),(2,t36644),(5,t36645),(7,t36646),(8,t36647)])
theorem t17030_ok : checkTreeNode 11 72 7 [4,0,0,1,5,0,3,0,0,2] [] [] t17030 = true := by
  dsimp only [t17030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36642_ok,t36643_ok,t36644_ok,t36645_ok,t36646_ok,t36647_ok]
  decide +kernel
def t17029 : CertTree := (.branch false t36636 [(1,t36637),(4,t36638),(5,t36639),(7,t36640),(8,t36641)])
theorem t17029_ok : checkTreeNode 11 72 7 [4,0,5,1,0,0,3,0,0,2] [] [] t17029 = true := by
  dsimp only [t17029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36636_ok,t36637_ok,t36638_ok,t36639_ok,t36640_ok,t36641_ok]
  decide +kernel
def t17028 : CertTree := (.branch false t36631 [(2,t36632),(4,t36633),(5,t36634),(7,t36635)])
theorem t17028_ok : checkTreeNode 11 72 7 [4,5,0,1,0,0,3,0,6,2] [] [] t17028 = true := by
  dsimp only [t17028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36631_ok,t36632_ok,t36633_ok,t36634_ok,t36635_ok]
  decide +kernel
def t17027 : CertTree := (.conflictDup 0 2 6 8)
theorem t17027_ok : checkTreeNode 11 72 7 [4,5,0,1,0,0,3,6,0,2] [] [] t17027 = true := by
  decide +kernel
def t17026 : CertTree := (.conflictDup 0 2 5 7)
theorem t17026_ok : checkTreeNode 11 72 7 [4,5,0,1,0,6,3,0,0,2] [] [] t17026 = true := by
  decide +kernel
def t17025 : CertTree := (.advance 3 5 t36630)
theorem t17025_ok : checkTreeNode 11 72 7 [4,5,0,1,6,0,3,0,0,2] [] [] t17025 = true := by
  dsimp only [t17025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36630_ok]
  decide +kernel
def t17024 : CertTree := (.dual 2 [(1,p 0x1544841c7962948)] [])
theorem t17024_ok : checkTreeNode 11 72 7 [4,5,6,1,0,0,3,0,0,2] [] [] t17024 = true := by
  decide +kernel
def t17023 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t17023_ok : checkTreeNode 11 72 7 [4,5,0,1,0,0,3,0,0,2] [6] [] t17023 = true := by
  decide +kernel
def t6022 : CertTree := (.branch false t17043 [(1,t17044),(2,t17045),(4,t17046),(5,t17047),(7,t17048)])
theorem t6022_ok : checkTreeNode 11 72 6 [4,0,0,1,0,0,3,0,5,2] [] [] t6022 = true := by
  dsimp only [t6022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17043_ok,t17044_ok,t17045_ok,t17046_ok,t17047_ok,t17048_ok]
  decide +kernel
def t6021 : CertTree := (.branch false t17037 [(1,t17038),(2,t17039),(4,t17040),(5,t17041),(8,t17042)])
theorem t6021_ok : checkTreeNode 11 72 6 [4,0,0,1,0,0,3,5,0,2] [] [] t6021 = true := by
  dsimp only [t6021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17037_ok,t17038_ok,t17039_ok,t17040_ok,t17041_ok,t17042_ok]
  decide +kernel
def t6020 : CertTree := (.branch false t17031 [(1,t17032),(2,t17033),(4,t17034),(7,t17035),(8,t17036)])
theorem t6020_ok : checkTreeNode 11 72 6 [4,0,0,1,0,5,3,0,0,2] [] [] t6020 = true := by
  dsimp only [t6020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17031_ok,t17032_ok,t17033_ok,t17034_ok,t17035_ok,t17036_ok]
  decide +kernel
def t6019 : CertTree := (.advance 3 5 t17030)
theorem t6019_ok : checkTreeNode 11 72 6 [4,0,0,1,5,0,3,0,0,2] [] [] t6019 = true := by
  dsimp only [t6019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17030_ok]
  decide +kernel
def t6018 : CertTree := (.advance 2 4 t17029)
theorem t6018_ok : checkTreeNode 11 72 6 [4,0,5,1,0,0,3,0,0,2] [] [] t6018 = true := by
  dsimp only [t6018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17029_ok]
  decide +kernel
def t6017 : CertTree := (.branch false t17023 [(2,t17024),(4,t17025),(5,t17026),(7,t17027),(8,t17028)])
theorem t6017_ok : checkTreeNode 11 72 6 [4,5,0,1,0,0,3,0,0,2] [] [] t6017 = true := by
  dsimp only [t6017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17023_ok,t17024_ok,t17025_ok,t17026_ok,t17027_ok,t17028_ok]
  decide +kernel
def t6016 : CertTree := (.dual 30 [(1,p 0x2aa9483954472906962882),(2,p 0x2aa9483913c62905922082),(2,p 0xa94840f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t6016_ok : checkTreeNode 11 72 6 [4,0,0,1,0,0,3,0,0,2] [5] [] t6016 = true := by
  decide +kernel
def t1660 : CertTree := (.branch false t6016 [(1,t6017),(2,t6018),(4,t6019),(5,t6020),(7,t6021),(8,t6022)])
theorem t1660_ok : checkTreeNode 11 72 5 [4,0,0,1,0,0,3,0,0,2] [] [] t1660 = true := by
  dsimp only [t1660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6016_ok,t6017_ok,t6018_ok,t6019_ok,t6020_ok,t6021_ok,t6022_ok]
  decide +kernel
end Pure11L72
