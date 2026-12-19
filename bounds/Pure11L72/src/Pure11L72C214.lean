import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230613 : CertTree := (.conflictDup 0 3 6 10)
theorem t230613_ok : checkTreeNode 11 72 21 [5,1,20,3,10,4,8,7,9,2] [] [] t230613 = true := by
  decide +kernel
def t230612 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230612_ok : checkTreeNode 11 72 21 [5,1,0,3,10,4,8,7,9,2] [20] [] t230612 = true := by
  decide +kernel
def t230593 : CertTree := (.branch false t230612 [(2,t230613)])
theorem t230593_ok : checkTreeNode 11 72 20 [5,1,0,3,10,4,8,7,9,2] [] [] t230593 = true := by
  dsimp only [t230593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230612_ok,t230613_ok]
  decide +kernel
def t230508 : CertTree := (.advance 5 8 t230593)
theorem t230508_ok : checkTreeNode 11 72 19 [5,1,0,3,10,4,8,7,9,2] [] [] t230508 = true := by
  dsimp only [t230508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230593_ok]
  decide +kernel
def t230196 : CertTree := (.advance 7 10 t230508)
theorem t230196_ok : checkTreeNode 11 72 18 [5,1,0,3,10,4,8,7,9,2] [] [] t230196 = true := by
  dsimp only [t230196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230508_ok]
  decide +kernel
def t229531 : CertTree := (.advance 3 6 t230196)
theorem t229531_ok : checkTreeNode 11 72 17 [5,1,0,3,10,4,8,7,9,2] [] [] t229531 = true := by
  dsimp only [t229531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230196_ok]
  decide +kernel
def t227819 : CertTree := (.conflictDup 2 4 7 9)
theorem t227819_ok : checkTreeNode 11 72 16 [5,1,15,3,10,4,8,11,7,2] [] [] t227819 = true := by
  decide +kernel
def t227818 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227818_ok : checkTreeNode 11 72 16 [5,1,0,3,10,4,8,11,7,2] [15] [] t227818 = true := by
  decide +kernel
def t227817 : CertTree := (.advance 7 9 t229531)
theorem t227817_ok : checkTreeNode 11 72 16 [5,1,0,3,10,4,8,7,9,2] [] [] t227817 = true := by
  dsimp only [t227817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229531_ok]
  decide +kernel
def t227816 : CertTree := (.conflictDup 0 4 7 10)
theorem t227816_ok : checkTreeNode 11 72 16 [5,1,15,3,9,4,7,14,8,2] [] [] t227816 = true := by
  decide +kernel
def t227815 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227815_ok : checkTreeNode 11 72 16 [5,1,0,3,9,4,7,14,8,2] [15] [] t227815 = true := by
  decide +kernel
def t224547 : CertTree := (.branch false t227818 [(2,t227819)])
theorem t224547_ok : checkTreeNode 11 72 15 [5,1,0,3,10,4,8,11,7,2] [] [] t224547 = true := by
  dsimp only [t224547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227818_ok,t227819_ok]
  decide +kernel
def t224546 : CertTree := (.advance 6 8 t227817)
theorem t224546_ok : checkTreeNode 11 72 15 [5,1,0,3,10,4,8,7,9,2] [] [] t224546 = true := by
  dsimp only [t224546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227817_ok]
  decide +kernel
def t224545 : CertTree := (.branch false t227815 [(2,t227816)])
theorem t224545_ok : checkTreeNode 11 72 15 [5,1,0,3,9,4,7,14,8,2] [] [] t224545 = true := by
  dsimp only [t224545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227815_ok,t227816_ok]
  decide +kernel
def t224544 : CertTree := (.conflictDup 0 3 4 7)
theorem t224544_ok : checkTreeNode 11 72 15 [5,1,14,3,9,4,7,0,8,2] [] [] t224544 = true := by
  decide +kernel
def t224543 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224543_ok : checkTreeNode 11 72 15 [5,1,0,3,9,4,7,0,8,2] [14] [] t224543 = true := by
  decide +kernel
def t217060 : CertTree := (.conflictDup 0 3 7 10)
theorem t217060_ok : checkTreeNode 11 72 14 [8,1,11,3,0,4,6,13,5,2] [] [] t217060 = true := by
  decide +kernel
def t217059 : CertTree := (.conflictDup 0 4 4 7)
theorem t217059_ok : checkTreeNode 11 72 14 [8,1,11,3,13,4,6,0,5,2] [] [] t217059 = true := by
  decide +kernel
def t217058 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217058_ok : checkTreeNode 11 72 14 [8,1,11,3,0,4,6,0,5,2] [13] [] t217058 = true := by
  decide +kernel
def t217057 : CertTree := (.conflictDup 0 4 7 9)
theorem t217057_ok : checkTreeNode 11 72 14 [6,1,11,3,0,4,5,13,8,2] [] [] t217057 = true := by
  decide +kernel
def t217056 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t217056_ok : checkTreeNode 11 72 14 [6,1,11,3,13,4,5,0,8,2] [] [] t217056 = true := by
  decide +kernel
def t217055 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t217055_ok : checkTreeNode 11 72 14 [6,1,11,3,0,4,5,0,8,2] [13] [] t217055 = true := by
  decide +kernel
def t217054 : CertTree := (.advance 4 6 t224547)
theorem t217054_ok : checkTreeNode 11 72 14 [5,1,0,3,10,4,8,11,7,2] [] [] t217054 = true := by
  dsimp only [t217054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224547_ok]
  decide +kernel
def t217053 : CertTree := (.conflictDup 5 7 7 9)
theorem t217053_ok : checkTreeNode 11 72 14 [5,1,0,3,8,4,13,10,7,2] [] [] t217053 = true := by
  decide +kernel
def t217052 : CertTree := (.conflictDup 0 3 7 10)
theorem t217052_ok : checkTreeNode 11 72 14 [5,1,13,3,8,4,0,10,7,2] [] [] t217052 = true := by
  decide +kernel
def t217051 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t217051_ok : checkTreeNode 11 72 14 [5,1,0,3,8,4,0,10,7,2] [13] [] t217051 = true := by
  decide +kernel
def t217050 : CertTree := (.conflictDup 4 7 7 10)
theorem t217050_ok : checkTreeNode 11 72 14 [5,1,0,3,8,4,10,13,7,2] [] [] t217050 = true := by
  decide +kernel
def t217049 : CertTree := (.conflictDup 1 3 5 7)
theorem t217049_ok : checkTreeNode 11 72 14 [5,1,13,3,8,4,10,0,7,2] [] [] t217049 = true := by
  decide +kernel
def t217048 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t217048_ok : checkTreeNode 11 72 14 [5,1,0,3,8,4,10,0,7,2] [13] [] t217048 = true := by
  decide +kernel
def t217047 : CertTree := (.advance 4 6 t224546)
theorem t217047_ok : checkTreeNode 11 72 14 [5,1,0,3,10,4,8,7,9,2] [] [] t217047 = true := by
  dsimp only [t217047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224546_ok]
  decide +kernel
def t217046 : CertTree := (.branch false t224543 [(2,t224544),(7,t224545)])
theorem t217046_ok : checkTreeNode 11 72 14 [5,1,0,3,9,4,7,0,8,2] [] [] t217046 = true := by
  dsimp only [t217046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224543_ok,t224544_ok,t224545_ok]
  decide +kernel
def t201989 : CertTree := (.conflictDup 3 6 6 8)
theorem t201989_ok : checkTreeNode 11 72 13 [8,1,0,3,11,4,6,12,5,2] [] [] t201989 = true := by
  decide +kernel
def t201988 : CertTree := (.conflictDup 0 3 4 7)
theorem t201988_ok : checkTreeNode 11 72 13 [8,1,12,3,11,4,6,0,5,2] [] [] t201988 = true := by
  decide +kernel
def t201987 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201987_ok : checkTreeNode 11 72 13 [8,1,0,3,11,4,6,0,5,2] [12] [] t201987 = true := by
  decide +kernel
def t201986 : CertTree := (.branch false t217058 [(4,t217059),(7,t217060)])
theorem t201986_ok : checkTreeNode 11 72 13 [8,1,11,3,0,4,6,0,5,2] [] [] t201986 = true := by
  dsimp only [t201986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217058_ok,t217059_ok,t217060_ok]
  decide +kernel
def t201985 : CertTree := (.conflictDup 4 7 7 10)
theorem t201985_ok : checkTreeNode 11 72 13 [6,1,0,3,12,4,5,11,8,2] [] [] t201985 = true := by
  decide +kernel
def t201984 : CertTree := (.conflictDup 0 3 7 9)
theorem t201984_ok : checkTreeNode 11 72 13 [6,1,12,3,0,4,5,11,8,2] [] [] t201984 = true := by
  decide +kernel
def t201983 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201983_ok : checkTreeNode 11 72 13 [6,1,0,3,0,4,5,11,8,2] [12] [] t201983 = true := by
  decide +kernel
def t201982 : CertTree := (.conflictDup 4 7 7 9)
theorem t201982_ok : checkTreeNode 11 72 13 [6,1,0,3,11,4,5,12,8,2] [] [] t201982 = true := by
  decide +kernel
def t201981 : CertTree := (.conflictDup 2 4 4 6)
theorem t201981_ok : checkTreeNode 11 72 13 [6,1,12,3,11,4,5,0,8,2] [] [] t201981 = true := by
  decide +kernel
def t201980 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201980_ok : checkTreeNode 11 72 13 [6,1,0,3,11,4,5,0,8,2] [12] [] t201980 = true := by
  decide +kernel
def t201979 : CertTree := (.branch false t217055 [(4,t217056),(7,t217057)])
theorem t201979_ok : checkTreeNode 11 72 13 [6,1,11,3,0,4,5,0,8,2] [] [] t201979 = true := by
  dsimp only [t201979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217055_ok,t217056_ok,t217057_ok]
  decide +kernel
def t201978 : CertTree := (.advance 3 5 t217054)
theorem t201978_ok : checkTreeNode 11 72 13 [5,1,0,3,10,4,8,11,7,2] [] [] t201978 = true := by
  dsimp only [t201978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217054_ok]
  decide +kernel
def t201977 : CertTree := (.branch false t217051 [(2,t217052),(6,t217053)])
theorem t201977_ok : checkTreeNode 11 72 13 [5,1,0,3,8,4,0,10,7,2] [] [] t201977 = true := by
  dsimp only [t201977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217051_ok,t217052_ok,t217053_ok]
  decide +kernel
def t201976 : CertTree := (.branch false t217048 [(2,t217049),(7,t217050)])
theorem t201976_ok : checkTreeNode 11 72 13 [5,1,0,3,8,4,10,0,7,2] [] [] t201976 = true := by
  dsimp only [t201976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217048_ok,t217049_ok,t217050_ok]
  decide +kernel
def t201975 : CertTree := (.advance 3 5 t217047)
theorem t201975_ok : checkTreeNode 11 72 13 [5,1,0,3,10,4,8,7,9,2] [] [] t201975 = true := by
  dsimp only [t201975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217047_ok]
  decide +kernel
def t201974 : CertTree := (.conflictDup 3 6 7 10)
theorem t201974_ok : checkTreeNode 11 72 13 [5,1,0,3,12,4,7,9,8,2] [] [] t201974 = true := by
  decide +kernel
def t201973 : CertTree := (.conflictDup 1 4 6 8)
theorem t201973_ok : checkTreeNode 11 72 13 [5,1,12,3,0,4,7,9,8,2] [] [] t201973 = true := by
  decide +kernel
def t201972 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201972_ok : checkTreeNode 11 72 13 [5,1,0,3,0,4,7,9,8,2] [12] [] t201972 = true := by
  decide +kernel
def t201971 : CertTree := (.advance 4 6 t217046)
theorem t201971_ok : checkTreeNode 11 72 13 [5,1,0,3,9,4,7,0,8,2] [] [] t201971 = true := by
  dsimp only [t201971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217046_ok]
  decide +kernel
def t175547 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t175547_ok : checkTreeNode 11 72 12 [8,1,0,3,0,4,6,11,5,2] [] [] t175547 = true := by
  decide +kernel
def t175546 : CertTree := (.branch false t201987 [(2,t201988),(7,t201989)])
theorem t175546_ok : checkTreeNode 11 72 12 [8,1,0,3,11,4,6,0,5,2] [] [] t175546 = true := by
  dsimp only [t175546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201987_ok,t201988_ok,t201989_ok]
  decide +kernel
def t175545 : CertTree := (.advance 1 3 t201986)
theorem t175545_ok : checkTreeNode 11 72 12 [8,1,11,3,0,4,6,0,5,2] [] [] t175545 = true := by
  dsimp only [t175545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201986_ok]
  decide +kernel
def t175544 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t175544_ok : checkTreeNode 11 72 12 [8,1,0,3,0,4,6,0,5,2] [11] [] t175544 = true := by
  decide +kernel
def t175543 : CertTree := (.branch false t201983 [(2,t201984),(4,t201985)])
theorem t175543_ok : checkTreeNode 11 72 12 [6,1,0,3,0,4,5,11,8,2] [] [] t175543 = true := by
  dsimp only [t175543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201983_ok,t201984_ok,t201985_ok]
  decide +kernel
def t175542 : CertTree := (.branch false t201980 [(2,t201981),(7,t201982)])
theorem t175542_ok : checkTreeNode 11 72 12 [6,1,0,3,11,4,5,0,8,2] [] [] t175542 = true := by
  dsimp only [t175542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201980_ok,t201981_ok,t201982_ok]
  decide +kernel
def t175541 : CertTree := (.advance 1 3 t201979)
theorem t175541_ok : checkTreeNode 11 72 12 [6,1,11,3,0,4,5,0,8,2] [] [] t175541 = true := by
  dsimp only [t175541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201979_ok]
  decide +kernel
def t175540 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t175540_ok : checkTreeNode 11 72 12 [6,1,0,3,0,4,5,0,8,2] [11] [] t175540 = true := by
  decide +kernel
def t175539 : CertTree := (.conflictDup 4 6 7 9)
theorem t175539_ok : checkTreeNode 11 72 12 [5,1,0,3,11,4,10,8,7,2] [] [] t175539 = true := by
  decide +kernel
def t175538 : CertTree := (.conflictDup 0 3 7 10)
theorem t175538_ok : checkTreeNode 11 72 12 [5,1,11,3,0,4,10,8,7,2] [] [] t175538 = true := by
  decide +kernel
def t175537 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175537_ok : checkTreeNode 11 72 12 [5,1,0,3,0,4,10,8,7,2] [11] [] t175537 = true := by
  decide +kernel
def t175536 : CertTree := (.conflictDup 3 6 6 8)
theorem t175536_ok : checkTreeNode 11 72 12 [5,1,0,3,11,4,8,10,7,2] [] [] t175536 = true := by
  decide +kernel
def t175535 : CertTree := (.conflictDup 0 3 7 9)
theorem t175535_ok : checkTreeNode 11 72 12 [5,1,11,3,0,4,8,10,7,2] [] [] t175535 = true := by
  decide +kernel
def t175534 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175534_ok : checkTreeNode 11 72 12 [5,1,0,3,0,4,8,10,7,2] [11] [] t175534 = true := by
  decide +kernel
def t175533 : CertTree := (.advance 5 7 t201978)
theorem t175533_ok : checkTreeNode 11 72 12 [5,1,0,3,10,4,8,11,7,2] [] [] t175533 = true := by
  dsimp only [t175533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201978_ok]
  decide +kernel
def t175532 : CertTree := (.conflictDup 1 3 5 7)
theorem t175532_ok : checkTreeNode 11 72 12 [5,1,11,3,10,4,8,0,7,2] [] [] t175532 = true := by
  decide +kernel
def t175531 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t175531_ok : checkTreeNode 11 72 12 [5,1,0,3,10,4,8,0,7,2] [11] [] t175531 = true := by
  decide +kernel
def t175530 : CertTree := (.advance 4 6 t201977)
theorem t175530_ok : checkTreeNode 11 72 12 [5,1,0,3,8,4,0,10,7,2] [] [] t175530 = true := by
  dsimp only [t175530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201977_ok]
  decide +kernel
def t175529 : CertTree := (.advance 4 6 t201976)
theorem t175529_ok : checkTreeNode 11 72 12 [5,1,0,3,8,4,10,0,7,2] [] [] t175529 = true := by
  dsimp only [t175529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201976_ok]
  decide +kernel
def t175528 : CertTree := (.conflictDup 4 6 7 9)
theorem t175528_ok : checkTreeNode 11 72 12 [5,1,0,3,11,4,9,7,8,2] [] [] t175528 = true := by
  decide +kernel
def t175527 : CertTree := (.conflictDup 0 3 7 10)
theorem t175527_ok : checkTreeNode 11 72 12 [5,1,11,3,0,4,9,7,8,2] [] [] t175527 = true := by
  decide +kernel
def t175526 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t175526_ok : checkTreeNode 11 72 12 [5,1,0,3,0,4,9,7,8,2] [11] [] t175526 = true := by
  decide +kernel
def t175525 : CertTree := (.conflictDup 5 7 7 9)
theorem t175525_ok : checkTreeNode 11 72 12 [5,1,0,3,9,4,11,7,8,2] [] [] t175525 = true := by
  decide +kernel
def t175524 : CertTree := (.conflictDup 0 3 7 10)
theorem t175524_ok : checkTreeNode 11 72 12 [5,1,11,3,9,4,0,7,8,2] [] [] t175524 = true := by
  decide +kernel
def t175523 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t175523_ok : checkTreeNode 11 72 12 [5,1,0,3,9,4,0,7,8,2] [11] [] t175523 = true := by
  decide +kernel
def t175522 : CertTree := (.advance 5 7 t201975)
theorem t175522_ok : checkTreeNode 11 72 12 [5,1,0,3,10,4,8,7,9,2] [] [] t175522 = true := by
  dsimp only [t175522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201975_ok]
  decide +kernel
def t175521 : CertTree := (.branch false t201972 [(2,t201973),(4,t201974)])
theorem t175521_ok : checkTreeNode 11 72 12 [5,1,0,3,0,4,7,9,8,2] [] [] t175521 = true := by
  dsimp only [t175521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201972_ok,t201973_ok,t201974_ok]
  decide +kernel
def t175520 : CertTree := (.advance 3 5 t201971)
theorem t175520_ok : checkTreeNode 11 72 12 [5,1,0,3,9,4,7,0,8,2] [] [] t175520 = true := by
  dsimp only [t175520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201971_ok]
  decide +kernel
def t140989 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t140989_ok : checkTreeNode 11 72 11 [8,1,0,3,0,4,10,6,5,2] [] [] t140989 = true := by
  decide +kernel
def t140988 : CertTree := (.conflictDup 3 5 7 10)
theorem t140988_ok : checkTreeNode 11 72 11 [8,1,0,3,10,4,0,6,5,2] [] [] t140988 = true := by
  decide +kernel
def t140987 : CertTree := (.conflictDup 2 4 7 10)
theorem t140987_ok : checkTreeNode 11 72 11 [8,1,10,3,0,4,0,6,5,2] [] [] t140987 = true := by
  decide +kernel
def t140986 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140986_ok : checkTreeNode 11 72 11 [8,1,0,3,0,4,0,6,5,2] [10] [] t140986 = true := by
  decide +kernel
def t140985 : CertTree := (.branch false t175544 [(2,t175545),(4,t175546),(7,t175547)])
theorem t140985_ok : checkTreeNode 11 72 11 [8,1,0,3,0,4,6,0,5,2] [] [] t140985 = true := by
  dsimp only [t140985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175544_ok,t175545_ok,t175546_ok,t175547_ok]
  decide +kernel
def t140984 : CertTree := (.branch false t175540 [(2,t175541),(4,t175542),(7,t175543)])
theorem t140984_ok : checkTreeNode 11 72 11 [6,1,0,3,0,4,5,0,8,2] [] [] t140984 = true := by
  dsimp only [t140984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175540_ok,t175541_ok,t175542_ok,t175543_ok]
  decide +kernel
def t140983 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t140983_ok : checkTreeNode 11 72 11 [6,1,0,3,0,4,5,8,10,2] [] [] t140983 = true := by
  decide +kernel
def t140982 : CertTree := (.conflictDup 3 5 6 8)
theorem t140982_ok : checkTreeNode 11 72 11 [6,1,0,3,10,4,5,8,0,2] [] [] t140982 = true := by
  decide +kernel
def t140981 : CertTree := (.conflictDup 2 4 6 8)
theorem t140981_ok : checkTreeNode 11 72 11 [6,1,10,3,0,4,5,8,0,2] [] [] t140981 = true := by
  decide +kernel
def t140980 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t140980_ok : checkTreeNode 11 72 11 [6,1,0,3,0,4,5,8,0,2] [10] [] t140980 = true := by
  decide +kernel
def t140979 : CertTree := (.branch false t175537 [(2,t175538),(4,t175539)])
theorem t140979_ok : checkTreeNode 11 72 11 [5,1,0,3,0,4,10,8,7,2] [] [] t140979 = true := by
  dsimp only [t140979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175537_ok,t175538_ok,t175539_ok]
  decide +kernel
def t140978 : CertTree := (.conflictDup 3 6 7 10)
theorem t140978_ok : checkTreeNode 11 72 11 [5,1,0,3,10,4,0,8,7,2] [] [] t140978 = true := by
  decide +kernel
def t140977 : CertTree := (.dual 5 [(1,p 0x111ce61a2948),(2,p 0x739c294a)] [])
theorem t140977_ok : checkTreeNode 11 72 11 [5,1,10,3,0,4,0,8,7,2] [] [] t140977 = true := by
  decide +kernel
def t140976 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t140976_ok : checkTreeNode 11 72 11 [5,1,0,3,0,4,0,8,7,2] [10] [] t140976 = true := by
  decide +kernel
def t140975 : CertTree := (.branch false t175534 [(2,t175535),(4,t175536)])
theorem t140975_ok : checkTreeNode 11 72 11 [5,1,0,3,0,4,8,10,7,2] [] [] t140975 = true := by
  dsimp only [t140975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175534_ok,t175535_ok,t175536_ok]
  decide +kernel
def t140974 : CertTree := (.branch false t175531 [(2,t175532),(7,t175533)])
theorem t140974_ok : checkTreeNode 11 72 11 [5,1,0,3,10,4,8,0,7,2] [] [] t140974 = true := by
  dsimp only [t140974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175531_ok,t175532_ok,t175533_ok]
  decide +kernel
def t140973 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t140973_ok : checkTreeNode 11 72 11 [5,1,10,3,0,4,8,0,7,2] [] [] t140973 = true := by
  decide +kernel
def t140972 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t140972_ok : checkTreeNode 11 72 11 [5,1,0,3,0,4,8,0,7,2] [10] [] t140972 = true := by
  decide +kernel
def t140971 : CertTree := (.advance 3 5 t175530)
theorem t140971_ok : checkTreeNode 11 72 11 [5,1,0,3,8,4,0,10,7,2] [] [] t140971 = true := by
  dsimp only [t140971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175530_ok]
  decide +kernel
def t140970 : CertTree := (.advance 3 5 t175529)
theorem t140970_ok : checkTreeNode 11 72 11 [5,1,0,3,8,4,10,0,7,2] [] [] t140970 = true := by
  dsimp only [t140970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175529_ok]
  decide +kernel
def t140969 : CertTree := (.conflictDup 1 3 3 5)
theorem t140969_ok : checkTreeNode 11 72 11 [5,1,10,3,8,4,0,0,7,2] [] [] t140969 = true := by
  decide +kernel
def t140968 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t140968_ok : checkTreeNode 11 72 11 [5,1,0,3,8,4,0,0,7,2] [10] [] t140968 = true := by
  decide +kernel
def t140967 : CertTree := (.branch false t175526 [(2,t175527),(4,t175528)])
theorem t140967_ok : checkTreeNode 11 72 11 [5,1,0,3,0,4,9,7,8,2] [] [] t140967 = true := by
  dsimp only [t140967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175526_ok,t175527_ok,t175528_ok]
  decide +kernel
def t140966 : CertTree := (.branch false t175523 [(2,t175524),(6,t175525)])
theorem t140966_ok : checkTreeNode 11 72 11 [5,1,0,3,9,4,0,7,8,2] [] [] t140966 = true := by
  dsimp only [t140966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175523_ok,t175524_ok,t175525_ok]
  decide +kernel
def t140965 : CertTree := (.advance 8 10 t175522)
theorem t140965_ok : checkTreeNode 11 72 11 [5,1,0,3,10,4,8,7,9,2] [] [] t140965 = true := by
  dsimp only [t140965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175522_ok]
  decide +kernel
def t140964 : CertTree := (.conflictDup 1 3 8 10)
theorem t140964_ok : checkTreeNode 11 72 11 [5,1,10,3,0,4,8,7,9,2] [] [] t140964 = true := by
  decide +kernel
def t140963 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140963_ok : checkTreeNode 11 72 11 [5,1,0,3,0,4,8,7,9,2] [10] [] t140963 = true := by
  decide +kernel
def t140962 : CertTree := (.conflictDup 4 6 8 10)
theorem t140962_ok : checkTreeNode 11 72 11 [5,1,0,3,8,4,9,7,10,2] [] [] t140962 = true := by
  decide +kernel
def t140961 : CertTree := (.conflictDup 0 3 6 8)
theorem t140961_ok : checkTreeNode 11 72 11 [5,1,10,3,8,4,9,7,0,2] [] [] t140961 = true := by
  decide +kernel
def t140960 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140960_ok : checkTreeNode 11 72 11 [5,1,0,3,8,4,9,7,0,2] [10] [] t140960 = true := by
  decide +kernel
def t140959 : CertTree := (.advance 5 7 t175521)
theorem t140959_ok : checkTreeNode 11 72 11 [5,1,0,3,0,4,7,9,8,2] [] [] t140959 = true := by
  dsimp only [t140959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175521_ok]
  decide +kernel
def t140958 : CertTree := (.advance 5 7 t175520)
theorem t140958_ok : checkTreeNode 11 72 11 [5,1,0,3,9,4,7,0,8,2] [] [] t140958 = true := by
  dsimp only [t140958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175520_ok]
  decide +kernel
def t101641 : CertTree := (.branch false t140986 [(2,t140987),(4,t140988),(6,t140989)])
theorem t101641_ok : checkTreeNode 11 72 10 [8,1,0,3,0,4,0,6,5,2] [] [] t101641 = true := by
  dsimp only [t101641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140986_ok,t140987_ok,t140988_ok,t140989_ok]
  decide +kernel
def t101640 : CertTree := (.advance 5 7 t140985)
theorem t101640_ok : checkTreeNode 11 72 10 [8,1,0,3,0,4,6,0,5,2] [] [] t101640 = true := by
  dsimp only [t101640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140985_ok]
  decide +kernel
def t101639 : CertTree := (.conflictDup 5 7 7 9)
theorem t101639_ok : checkTreeNode 11 72 10 [6,1,0,3,0,4,9,5,8,2] [] [] t101639 = true := by
  decide +kernel
def t101638 : CertTree := (.conflictDup 4 6 7 9)
theorem t101638_ok : checkTreeNode 11 72 10 [6,1,0,3,9,4,0,5,8,2] [] [] t101638 = true := by
  decide +kernel
def t101637 : CertTree := (.conflictDup 1 3 8 10)
theorem t101637_ok : checkTreeNode 11 72 10 [6,1,9,3,0,4,0,5,8,2] [] [] t101637 = true := by
  decide +kernel
def t101636 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101636_ok : checkTreeNode 11 72 10 [6,1,0,3,0,4,0,5,8,2] [9] [] t101636 = true := by
  decide +kernel
def t101635 : CertTree := (.dual 11 [(1,p 0x22314824418820c2),(1,p 0x1e314824418818c2)] [])
theorem t101635_ok : checkTreeNode 11 72 10 [6,1,0,3,0,4,8,5,9,2] [] [] t101635 = true := by
  decide +kernel
def t101634 : CertTree := (.conflictDup 4 6 6 8)
theorem t101634_ok : checkTreeNode 11 72 10 [6,1,0,3,9,4,8,5,0,2] [] [] t101634 = true := by
  decide +kernel
def t101633 : CertTree := (.conflictDup 1 4 6 8)
theorem t101633_ok : checkTreeNode 11 72 10 [6,1,9,3,0,4,8,5,0,2] [] [] t101633 = true := by
  decide +kernel
def t101632 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101632_ok : checkTreeNode 11 72 10 [6,1,0,3,0,4,8,5,0,2] [9] [] t101632 = true := by
  decide +kernel
def t101631 : CertTree := (.conflictDup 3 5 8 10)
theorem t101631_ok : checkTreeNode 11 72 10 [6,1,0,3,8,4,0,5,9,2] [] [] t101631 = true := by
  decide +kernel
def t101630 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t101630_ok : checkTreeNode 11 72 10 [6,1,0,3,8,4,9,5,0,2] [] [] t101630 = true := by
  decide +kernel
def t101629 : CertTree := (.conflictDup 2 4 4 6)
theorem t101629_ok : checkTreeNode 11 72 10 [6,1,9,3,8,4,0,5,0,2] [] [] t101629 = true := by
  decide +kernel
def t101628 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101628_ok : checkTreeNode 11 72 10 [6,1,0,3,8,4,0,5,0,2] [9] [] t101628 = true := by
  decide +kernel
def t101627 : CertTree := (.advance 8 10 t140984)
theorem t101627_ok : checkTreeNode 11 72 10 [6,1,0,3,0,4,5,0,8,2] [] [] t101627 = true := by
  dsimp only [t101627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140984_ok]
  decide +kernel
def t101626 : CertTree := (.branch false t140980 [(2,t140981),(4,t140982),(8,t140983)])
theorem t101626_ok : checkTreeNode 11 72 10 [6,1,0,3,0,4,5,8,0,2] [] [] t101626 = true := by
  dsimp only [t101626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140980_ok,t140981_ok,t140982_ok,t140983_ok]
  decide +kernel
def t101625 : CertTree := (.branch false t140976 [(2,t140977),(4,t140978),(6,t140979)])
theorem t101625_ok : checkTreeNode 11 72 10 [5,1,0,3,0,4,0,8,7,2] [] [] t101625 = true := by
  dsimp only [t101625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140976_ok,t140977_ok,t140978_ok,t140979_ok]
  decide +kernel
def t101624 : CertTree := (.branch false t140972 [(2,t140973),(4,t140974),(7,t140975)])
theorem t101624_ok : checkTreeNode 11 72 10 [5,1,0,3,0,4,8,0,7,2] [] [] t101624 = true := by
  dsimp only [t101624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140972_ok,t140973_ok,t140974_ok,t140975_ok]
  decide +kernel
def t101623 : CertTree := (.branch false t140968 [(2,t140969),(6,t140970),(7,t140971)])
theorem t101623_ok : checkTreeNode 11 72 10 [5,1,0,3,8,4,0,0,7,2] [] [] t101623 = true := by
  dsimp only [t101623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140968_ok,t140969_ok,t140970_ok,t140971_ok]
  decide +kernel
def t101622 : CertTree := (.advance 8 10 t140967)
theorem t101622_ok : checkTreeNode 11 72 10 [5,1,0,3,0,4,9,7,8,2] [] [] t101622 = true := by
  dsimp only [t101622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140967_ok]
  decide +kernel
def t101621 : CertTree := (.advance 8 10 t140966)
theorem t101621_ok : checkTreeNode 11 72 10 [5,1,0,3,9,4,0,7,8,2] [] [] t101621 = true := by
  dsimp only [t101621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140966_ok]
  decide +kernel
def t101620 : CertTree := (.conflictDup 1 3 8 10)
theorem t101620_ok : checkTreeNode 11 72 10 [5,1,9,3,0,4,0,7,8,2] [] [] t101620 = true := by
  decide +kernel
def t101619 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101619_ok : checkTreeNode 11 72 10 [5,1,0,3,0,4,0,7,8,2] [9] [] t101619 = true := by
  decide +kernel
def t101618 : CertTree := (.branch false t140963 [(2,t140964),(4,t140965)])
theorem t101618_ok : checkTreeNode 11 72 10 [5,1,0,3,0,4,8,7,9,2] [] [] t101618 = true := by
  dsimp only [t101618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140963_ok,t140964_ok,t140965_ok]
  decide +kernel
def t101617 : CertTree := (.conflictDup 3 5 5 7)
theorem t101617_ok : checkTreeNode 11 72 10 [5,1,0,3,9,4,8,7,0,2] [] [] t101617 = true := by
  decide +kernel
def t101616 : CertTree := (.conflictDup 0 3 6 8)
theorem t101616_ok : checkTreeNode 11 72 10 [5,1,9,3,0,4,8,7,0,2] [] [] t101616 = true := by
  decide +kernel
def t101615 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101615_ok : checkTreeNode 11 72 10 [5,1,0,3,0,4,8,7,0,2] [9] [] t101615 = true := by
  decide +kernel
def t101614 : CertTree := (.conflictDup 3 5 8 10)
theorem t101614_ok : checkTreeNode 11 72 10 [5,1,0,3,8,4,0,7,9,2] [] [] t101614 = true := by
  decide +kernel
def t101613 : CertTree := (.branch false t140960 [(2,t140961),(8,t140962)])
theorem t101613_ok : checkTreeNode 11 72 10 [5,1,0,3,8,4,9,7,0,2] [] [] t101613 = true := by
  dsimp only [t101613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140960_ok,t140961_ok,t140962_ok]
  decide +kernel
def t101612 : CertTree := (.conflictDup 2 4 4 6)
theorem t101612_ok : checkTreeNode 11 72 10 [5,1,9,3,8,4,0,7,0,2] [] [] t101612 = true := by
  decide +kernel
def t101611 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101611_ok : checkTreeNode 11 72 10 [5,1,0,3,8,4,0,7,0,2] [9] [] t101611 = true := by
  decide +kernel
def t101610 : CertTree := (.advance 8 10 t140959)
theorem t101610_ok : checkTreeNode 11 72 10 [5,1,0,3,0,4,7,9,8,2] [] [] t101610 = true := by
  dsimp only [t101610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140959_ok]
  decide +kernel
def t101609 : CertTree := (.advance 8 10 t140958)
theorem t101609_ok : checkTreeNode 11 72 10 [5,1,0,3,9,4,7,0,8,2] [] [] t101609 = true := by
  dsimp only [t101609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140958_ok]
  decide +kernel
def t101608 : CertTree := (.conflictDup 1 3 8 10)
theorem t101608_ok : checkTreeNode 11 72 10 [5,1,9,3,0,4,7,0,8,2] [] [] t101608 = true := by
  decide +kernel
def t101607 : CertTree := (.dual 10002 [(196,p 0x2a520e29062641483c718838c2),(588,p 0x2a520e25061e394824418820c2),(589,p 0x264a0e21061e314824418820c2)] [])
theorem t101607_ok : checkTreeNode 11 72 10 [5,1,0,3,0,4,7,0,8,2] [9] [] t101607 = true := by
  decide +kernel
def t101606 : CertTree := (.conflictDup 5 7 8 10)
theorem t101606_ok : checkTreeNode 11 72 10 [5,1,0,3,0,4,7,8,9,2] [] [] t101606 = true := by
  decide +kernel
def t101605 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c2c518820c2)] [])
theorem t101605_ok : checkTreeNode 11 72 10 [5,1,0,3,9,4,7,8,0,2] [] [] t101605 = true := by
  decide +kernel
def t101604 : CertTree := (.conflictDup 0 3 6 8)
theorem t101604_ok : checkTreeNode 11 72 10 [5,1,9,3,0,4,7,8,0,2] [] [] t101604 = true := by
  decide +kernel
def t101603 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101603_ok : checkTreeNode 11 72 10 [5,1,0,3,0,4,7,8,0,2] [9] [] t101603 = true := by
  decide +kernel
def t101602 : CertTree := (.conflictDup 4 6 8 10)
theorem t101602_ok : checkTreeNode 11 72 10 [5,1,0,3,7,4,0,8,9,2] [] [] t101602 = true := by
  decide +kernel
def t101601 : CertTree := (.dual 10000 [(909,p 0x15292814938a498524a34618828c2),(455,p 0x5252)] [])
theorem t101601_ok : checkTreeNode 11 72 10 [5,1,0,3,7,4,9,8,0,2] [] [] t101601 = true := by
  decide +kernel
def t101600 : CertTree := (.conflictDup 1 3 3 5)
theorem t101600_ok : checkTreeNode 11 72 10 [5,1,9,3,7,4,0,8,0,2] [] [] t101600 = true := by
  decide +kernel
def t101599 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101599_ok : checkTreeNode 11 72 10 [5,1,0,3,7,4,0,8,0,2] [9] [] t101599 = true := by
  decide +kernel
def t62708 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62708_ok : checkTreeNode 11 72 9 [0,1,0,3,0,4,8,6,5,2] [] [] t62708 = true := by
  decide +kernel
def t62707 : CertTree := (.conflictDup 3 5 7 9)
theorem t62707_ok : checkTreeNode 11 72 9 [0,1,0,3,8,4,0,6,5,2] [] [] t62707 = true := by
  decide +kernel
def t62706 : CertTree := (.conflictDup 2 4 7 9)
theorem t62706_ok : checkTreeNode 11 72 9 [0,1,8,3,0,4,0,6,5,2] [] [] t62706 = true := by
  decide +kernel
def t62705 : CertTree := (.advance 0 2 t101641)
theorem t62705_ok : checkTreeNode 11 72 9 [8,1,0,3,0,4,0,6,5,2] [] [] t62705 = true := by
  dsimp only [t62705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101641_ok]
  decide +kernel
def t62704 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t62704_ok : checkTreeNode 11 72 9 [0,1,0,3,0,4,0,6,5,2] [8] [] t62704 = true := by
  decide +kernel
def t62703 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62703_ok : checkTreeNode 11 72 9 [0,1,0,3,0,4,6,8,5,2] [] [] t62703 = true := by
  decide +kernel
def t62702 : CertTree := (.dual 13 [(1,p 0x2a520e290614828841078e310b)] [])
theorem t62702_ok : checkTreeNode 11 72 9 [0,1,0,3,8,4,6,0,5,2] [] [] t62702 = true := by
  decide +kernel
def t62701 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a30a510b),(2,p 0x15290710830f18a40a5189),(2,p 0xa42068a5207),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62701_ok : checkTreeNode 11 72 9 [0,1,8,3,0,4,6,0,5,2] [] [] t62701 = true := by
  decide +kernel
def t62700 : CertTree := (.advance 0 2 t101640)
theorem t62700_ok : checkTreeNode 11 72 9 [8,1,0,3,0,4,6,0,5,2] [] [] t62700 = true := by
  dsimp only [t62700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101640_ok]
  decide +kernel
def t62699 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t62699_ok : checkTreeNode 11 72 9 [0,1,0,3,0,4,6,0,5,2] [8] [] t62699 = true := by
  decide +kernel
def t62698 : CertTree := (.branch false t101636 [(2,t101637),(4,t101638),(6,t101639)])
theorem t62698_ok : checkTreeNode 11 72 9 [6,1,0,3,0,4,0,5,8,2] [] [] t62698 = true := by
  dsimp only [t62698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101636_ok,t101637_ok,t101638_ok,t101639_ok]
  decide +kernel
def t62697 : CertTree := (.branch false t101632 [(2,t101633),(4,t101634),(8,t101635)])
theorem t62697_ok : checkTreeNode 11 72 9 [6,1,0,3,0,4,8,5,0,2] [] [] t62697 = true := by
  dsimp only [t62697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101632_ok,t101633_ok,t101634_ok,t101635_ok]
  decide +kernel
def t62696 : CertTree := (.branch false t101628 [(2,t101629),(6,t101630),(8,t101631)])
theorem t62696_ok : checkTreeNode 11 72 9 [6,1,0,3,8,4,0,5,0,2] [] [] t62696 = true := by
  dsimp only [t62696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101628_ok,t101629_ok,t101630_ok,t101631_ok]
  decide +kernel
def t62695 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t62695_ok : checkTreeNode 11 72 9 [6,1,8,3,0,4,0,5,0,2] [] [] t62695 = true := by
  decide +kernel
def t62694 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t62694_ok : checkTreeNode 11 72 9 [6,1,0,3,0,4,0,5,0,2] [8] [] t62694 = true := by
  decide +kernel
def t62693 : CertTree := (.advance 5 7 t101627)
theorem t62693_ok : checkTreeNode 11 72 9 [6,1,0,3,0,4,5,0,8,2] [] [] t62693 = true := by
  dsimp only [t62693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101627_ok]
  decide +kernel
def t62692 : CertTree := (.advance 5 7 t101626)
theorem t62692_ok : checkTreeNode 11 72 9 [6,1,0,3,0,4,5,8,0,2] [] [] t62692 = true := by
  dsimp only [t62692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101626_ok]
  decide +kernel
def t62691 : CertTree := (.dual 9997 [(476,p 0x555290714830941442083c718828c2),(476,p 0x2aa948389418420a2c518820c2),(2381,p 0x4a52)] [])
theorem t62691_ok : checkTreeNode 11 72 9 [6,1,0,3,8,4,5,0,0,2] [] [] t62691 = true := by
  decide +kernel
def t62690 : CertTree := (.conflictDup 1 3 5 7)
theorem t62690_ok : checkTreeNode 11 72 9 [6,1,8,3,0,4,5,0,0,2] [] [] t62690 = true := by
  decide +kernel
def t62689 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t62689_ok : checkTreeNode 11 72 9 [6,1,0,3,0,4,5,0,0,2] [8] [] t62689 = true := by
  decide +kernel
def t62688 : CertTree := (.advance 8 10 t101625)
theorem t62688_ok : checkTreeNode 11 72 9 [5,1,0,3,0,4,0,8,7,2] [] [] t62688 = true := by
  dsimp only [t62688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101625_ok]
  decide +kernel
def t62687 : CertTree := (.advance 8 10 t101624)
theorem t62687_ok : checkTreeNode 11 72 9 [5,1,0,3,0,4,8,0,7,2] [] [] t62687 = true := by
  dsimp only [t62687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101624_ok]
  decide +kernel
def t62686 : CertTree := (.advance 8 10 t101623)
theorem t62686_ok : checkTreeNode 11 72 9 [5,1,0,3,8,4,0,0,7,2] [] [] t62686 = true := by
  dsimp only [t62686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101623_ok]
  decide +kernel
def t62685 : CertTree := (.conflictDup 1 3 8 10)
theorem t62685_ok : checkTreeNode 11 72 9 [5,1,8,3,0,4,0,0,7,2] [] [] t62685 = true := by
  decide +kernel
def t62684 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t62684_ok : checkTreeNode 11 72 9 [5,1,0,3,0,4,0,0,7,2] [8] [] t62684 = true := by
  decide +kernel
def t62683 : CertTree := (.branch false t101619 [(2,t101620),(4,t101621),(6,t101622)])
theorem t62683_ok : checkTreeNode 11 72 9 [5,1,0,3,0,4,0,7,8,2] [] [] t62683 = true := by
  dsimp only [t62683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101619_ok,t101620_ok,t101621_ok,t101622_ok]
  decide +kernel
def t62682 : CertTree := (.branch false t101615 [(2,t101616),(4,t101617),(8,t101618)])
theorem t62682_ok : checkTreeNode 11 72 9 [5,1,0,3,0,4,8,7,0,2] [] [] t62682 = true := by
  dsimp only [t62682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101615_ok,t101616_ok,t101617_ok,t101618_ok]
  decide +kernel
def t62681 : CertTree := (.branch false t101611 [(2,t101612),(6,t101613),(8,t101614)])
theorem t62681_ok : checkTreeNode 11 72 9 [5,1,0,3,8,4,0,7,0,2] [] [] t62681 = true := by
  dsimp only [t62681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101611_ok,t101612_ok,t101613_ok,t101614_ok]
  decide +kernel
def t62680 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t62680_ok : checkTreeNode 11 72 9 [5,1,8,3,0,4,0,7,0,2] [] [] t62680 = true := by
  decide +kernel
def t62679 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t62679_ok : checkTreeNode 11 72 9 [5,1,0,3,0,4,0,7,0,2] [8] [] t62679 = true := by
  decide +kernel
def t62678 : CertTree := (.branch false t101607 [(2,t101608),(4,t101609),(7,t101610)])
theorem t62678_ok : checkTreeNode 11 72 9 [5,1,0,3,0,4,7,0,8,2] [] [] t62678 = true := by
  dsimp only [t62678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101607_ok,t101608_ok,t101609_ok,t101610_ok]
  decide +kernel
def t62677 : CertTree := (.branch false t101603 [(2,t101604),(4,t101605),(8,t101606)])
theorem t62677_ok : checkTreeNode 11 72 9 [5,1,0,3,0,4,7,8,0,2] [] [] t62677 = true := by
  dsimp only [t62677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101603_ok,t101604_ok,t101605_ok,t101606_ok]
  decide +kernel
def t62676 : CertTree := (.conflictDup 3 5 5 7)
theorem t62676_ok : checkTreeNode 11 72 9 [5,1,0,3,8,4,7,0,0,2] [] [] t62676 = true := by
  decide +kernel
def t62675 : CertTree := (.conflictDup 2 4 5 7)
theorem t62675_ok : checkTreeNode 11 72 9 [5,1,8,3,0,4,7,0,0,2] [] [] t62675 = true := by
  decide +kernel
def t62674 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t62674_ok : checkTreeNode 11 72 9 [5,1,0,3,0,4,7,0,0,2] [8] [] t62674 = true := by
  decide +kernel
def t62673 : CertTree := (.conflictDup 3 5 8 10)
theorem t62673_ok : checkTreeNode 11 72 9 [5,1,0,3,7,4,0,0,8,2] [] [] t62673 = true := by
  decide +kernel
def t62672 : CertTree := (.branch false t101599 [(2,t101600),(6,t101601),(8,t101602)])
theorem t62672_ok : checkTreeNode 11 72 9 [5,1,0,3,7,4,0,8,0,2] [] [] t62672 = true := by
  dsimp only [t62672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101599_ok,t101600_ok,t101601_ok,t101602_ok]
  decide +kernel
def t62671 : CertTree := (.dual 9998 [(714,p 0x555290714830841442083c718830c2),(2143,p 0x2a4210)] [])
theorem t62671_ok : checkTreeNode 11 72 9 [5,1,0,3,7,4,8,0,0,2] [] [] t62671 = true := by
  decide +kernel
def t62670 : CertTree := (.conflictDup 2 4 4 6)
theorem t62670_ok : checkTreeNode 11 72 9 [5,1,8,3,7,4,0,0,0,2] [] [] t62670 = true := by
  decide +kernel
def t62669 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t62669_ok : checkTreeNode 11 72 9 [5,1,0,3,7,4,0,0,0,2] [8] [] t62669 = true := by
  decide +kernel
def t32008 : CertTree := (.branch false t62704 [(0,t62705),(2,t62706),(4,t62707),(6,t62708)])
theorem t32008_ok : checkTreeNode 11 72 8 [0,1,0,3,0,4,0,6,5,2] [] [] t32008 = true := by
  dsimp only [t32008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62704_ok,t62705_ok,t62706_ok,t62707_ok,t62708_ok]
  decide +kernel
def t32007 : CertTree := (.branch false t62699 [(0,t62700),(2,t62701),(4,t62702),(7,t62703)])
theorem t32007_ok : checkTreeNode 11 72 8 [0,1,0,3,0,4,6,0,5,2] [] [] t32007 = true := by
  dsimp only [t32007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62699_ok,t62700_ok,t62701_ok,t62702_ok,t62703_ok]
  decide +kernel
def t32006 : CertTree := (.conflictDup 5 7 7 9)
theorem t32006_ok : checkTreeNode 11 72 8 [0,1,0,3,0,4,7,5,6,2] [] [] t32006 = true := by
  decide +kernel
def t32005 : CertTree := (.conflictDup 4 6 7 9)
theorem t32005_ok : checkTreeNode 11 72 8 [0,1,0,3,7,4,0,5,6,2] [] [] t32005 = true := by
  decide +kernel
def t32004 : CertTree := (.conflictDup 1 3 8 10)
theorem t32004_ok : checkTreeNode 11 72 8 [0,1,7,3,0,4,0,5,6,2] [] [] t32004 = true := by
  decide +kernel
def t32003 : CertTree := (.conflictDup 0 2 8 10)
theorem t32003_ok : checkTreeNode 11 72 8 [7,1,0,3,0,4,0,5,6,2] [] [] t32003 = true := by
  decide +kernel
def t32002 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t32002_ok : checkTreeNode 11 72 8 [0,1,0,3,0,4,0,5,6,2] [7] [] t32002 = true := by
  decide +kernel
def t32001 : CertTree := (.branch false t62694 [(2,t62695),(4,t62696),(6,t62697),(8,t62698)])
theorem t32001_ok : checkTreeNode 11 72 8 [6,1,0,3,0,4,0,5,0,2] [] [] t32001 = true := by
  dsimp only [t32001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62694_ok,t62695_ok,t62696_ok,t62697_ok,t62698_ok]
  decide +kernel
def t32000 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t32000_ok : checkTreeNode 11 72 8 [0,1,0,3,0,4,5,7,6,2] [] [] t32000 = true := by
  decide +kernel
def t31999 : CertTree := (.dual 30 [(1,p 0x15290714830841468a310b),(2,p 0xa9483884185883109),(2,p 0xa4203863107),(1,p 0x5),(9,p 0x3)] [])
theorem t31999_ok : checkTreeNode 11 72 8 [0,1,0,3,7,4,5,0,6,2] [] [] t31999 = true := by
  decide +kernel
def t31998 : CertTree := (.conflictDup 1 3 8 10)
theorem t31998_ok : checkTreeNode 11 72 8 [0,1,7,3,0,4,5,0,6,2] [] [] t31998 = true := by
  decide +kernel
def t31997 : CertTree := (.conflictDup 0 2 8 10)
theorem t31997_ok : checkTreeNode 11 72 8 [7,1,0,3,0,4,5,0,6,2] [] [] t31997 = true := by
  decide +kernel
def t31996 : CertTree := (.dual 30 [(1,p 0x54a41c520c44729068a310b),(2,p 0x54a41c420c3c62905883109),(2,p 0x52103452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t31996_ok : checkTreeNode 11 72 8 [0,1,0,3,0,4,5,0,6,2] [7] [] t31996 = true := by
  decide +kernel
def t31995 : CertTree := (.branch false t62689 [(2,t62690),(4,t62691),(7,t62692),(8,t62693)])
theorem t31995_ok : checkTreeNode 11 72 8 [6,1,0,3,0,4,5,0,0,2] [] [] t31995 = true := by
  dsimp only [t31995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62689_ok,t62690_ok,t62691_ok,t62692_ok,t62693_ok]
  decide +kernel
def t31994 : CertTree := (.branch false t62684 [(2,t62685),(4,t62686),(6,t62687),(7,t62688)])
theorem t31994_ok : checkTreeNode 11 72 8 [5,1,0,3,0,4,0,0,7,2] [] [] t31994 = true := by
  dsimp only [t31994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62684_ok,t62685_ok,t62686_ok,t62687_ok,t62688_ok]
  decide +kernel
def t31993 : CertTree := (.branch false t62679 [(2,t62680),(4,t62681),(6,t62682),(8,t62683)])
theorem t31993_ok : checkTreeNode 11 72 8 [5,1,0,3,0,4,0,7,0,2] [] [] t31993 = true := by
  dsimp only [t31993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62679_ok,t62680_ok,t62681_ok,t62682_ok,t62683_ok]
  decide +kernel
def t31992 : CertTree := (.branch false t62674 [(2,t62675),(4,t62676),(7,t62677),(8,t62678)])
theorem t31992_ok : checkTreeNode 11 72 8 [5,1,0,3,0,4,7,0,0,2] [] [] t31992 = true := by
  dsimp only [t31992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62674_ok,t62675_ok,t62676_ok,t62677_ok,t62678_ok]
  decide +kernel
def t31991 : CertTree := (.branch false t62669 [(2,t62670),(6,t62671),(7,t62672),(8,t62673)])
theorem t31991_ok : checkTreeNode 11 72 8 [5,1,0,3,7,4,0,0,0,2] [] [] t31991 = true := by
  dsimp only [t31991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62669_ok,t62670_ok,t62671_ok,t62672_ok,t62673_ok]
  decide +kernel
def t31990 : CertTree := (.dual 10001 [(588,p 0x1555320e61e3148),(588,p 0x1555120e61e3148),(589,p 0x155511ce61e3148),(1176,p 0x1544739c294a)] [])
theorem t31990_ok : checkTreeNode 11 72 8 [5,1,7,3,0,4,0,0,0,2] [] [] t31990 = true := by
  decide +kernel
def t31989 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t31989_ok : checkTreeNode 11 72 8 [5,1,0,3,0,4,0,0,0,2] [7] [] t31989 = true := by
  decide +kernel
def t13425 : CertTree := (.advance 8 10 t32008)
theorem t13425_ok : checkTreeNode 11 72 7 [0,1,0,3,0,4,0,6,5,2] [] [] t13425 = true := by
  dsimp only [t13425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32008_ok]
  decide +kernel
def t13424 : CertTree := (.advance 8 10 t32007)
theorem t13424_ok : checkTreeNode 11 72 7 [0,1,0,3,0,4,6,0,5,2] [] [] t13424 = true := by
  dsimp only [t13424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32007_ok]
  decide +kernel
def t13423 : CertTree := (.dual 9998 [(833,p 0x55528e610728739068c310d),(834,p 0x88e7385),(833,p 0x108405),(833,p 0x5)] [])
theorem t13423_ok : checkTreeNode 11 72 7 [0,1,0,3,6,4,0,0,5,2] [] [] t13423 = true := by
  decide +kernel
def t13422 : CertTree := (.conflictDup 1 3 8 10)
theorem t13422_ok : checkTreeNode 11 72 7 [0,1,6,3,0,4,0,0,5,2] [] [] t13422 = true := by
  decide +kernel
def t13421 : CertTree := (.conflictDup 0 2 8 10)
theorem t13421_ok : checkTreeNode 11 72 7 [6,1,0,3,0,4,0,0,5,2] [] [] t13421 = true := by
  decide +kernel
def t13420 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t13420_ok : checkTreeNode 11 72 7 [0,1,0,3,0,4,0,0,5,2] [6] [] t13420 = true := by
  decide +kernel
def t13419 : CertTree := (.branch false t32002 [(0,t32003),(2,t32004),(4,t32005),(6,t32006)])
theorem t13419_ok : checkTreeNode 11 72 7 [0,1,0,3,0,4,0,5,6,2] [] [] t13419 = true := by
  dsimp only [t13419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32002_ok,t32003_ok,t32004_ok,t32005_ok,t32006_ok]
  decide +kernel
def t13418 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13418_ok : checkTreeNode 11 72 7 [0,1,0,3,0,4,6,5,0,2] [] [] t13418 = true := by
  decide +kernel
def t13417 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t13417_ok : checkTreeNode 11 72 7 [0,1,0,3,6,4,0,5,0,2] [] [] t13417 = true := by
  decide +kernel
def t13416 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13416_ok : checkTreeNode 11 72 7 [0,1,6,3,0,4,0,5,0,2] [] [] t13416 = true := by
  decide +kernel
def t13415 : CertTree := (.advance 0 2 t32001)
theorem t13415_ok : checkTreeNode 11 72 7 [6,1,0,3,0,4,0,5,0,2] [] [] t13415 = true := by
  dsimp only [t13415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32001_ok]
  decide +kernel
def t13414 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13414_ok : checkTreeNode 11 72 7 [0,1,0,3,0,4,0,5,0,2] [6] [] t13414 = true := by
  decide +kernel
def t13413 : CertTree := (.branch false t31996 [(0,t31997),(2,t31998),(4,t31999),(7,t32000)])
theorem t13413_ok : checkTreeNode 11 72 7 [0,1,0,3,0,4,5,0,6,2] [] [] t13413 = true := by
  dsimp only [t13413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31996_ok,t31997_ok,t31998_ok,t31999_ok,t32000_ok]
  decide +kernel
def t13412 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13412_ok : checkTreeNode 11 72 7 [0,1,0,3,0,4,5,6,0,2] [] [] t13412 = true := by
  decide +kernel
def t13411 : CertTree := (.conflictDup 3 5 5 7)
theorem t13411_ok : checkTreeNode 11 72 7 [0,1,0,3,6,4,5,0,0,2] [] [] t13411 = true := by
  decide +kernel
def t13410 : CertTree := (.conflictDup 2 4 5 7)
theorem t13410_ok : checkTreeNode 11 72 7 [0,1,6,3,0,4,5,0,0,2] [] [] t13410 = true := by
  decide +kernel
def t13409 : CertTree := (.advance 0 2 t31995)
theorem t13409_ok : checkTreeNode 11 72 7 [6,1,0,3,0,4,5,0,0,2] [] [] t13409 = true := by
  dsimp only [t13409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31995_ok]
  decide +kernel
def t13408 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44729068a310b),(2,p 0x1554a41c420c3c62905883109),(2,p 0x2a52103452903863107),(1,p 0x29290a5285),(9,p 0x3)] [])
theorem t13408_ok : checkTreeNode 11 72 7 [0,1,0,3,0,4,5,0,0,2] [6] [] t13408 = true := by
  decide +kernel
def t13407 : CertTree := (.branch false t31989 [(2,t31990),(4,t31991),(6,t31992),(7,t31993),(8,t31994)])
theorem t13407_ok : checkTreeNode 11 72 7 [5,1,0,3,0,4,0,0,0,2] [] [] t13407 = true := by
  dsimp only [t13407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31989_ok,t31990_ok,t31991_ok,t31992_ok,t31993_ok,t31994_ok]
  decide +kernel
def t4346 : CertTree := (.branch false t13420 [(0,t13421),(2,t13422),(4,t13423),(6,t13424),(7,t13425)])
theorem t4346_ok : checkTreeNode 11 72 6 [0,1,0,3,0,4,0,0,5,2] [] [] t4346 = true := by
  dsimp only [t4346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13420_ok,t13421_ok,t13422_ok,t13423_ok,t13424_ok,t13425_ok]
  decide +kernel
def t4345 : CertTree := (.branch false t13414 [(0,t13415),(2,t13416),(4,t13417),(6,t13418),(8,t13419)])
theorem t4345_ok : checkTreeNode 11 72 6 [0,1,0,3,0,4,0,5,0,2] [] [] t4345 = true := by
  dsimp only [t4345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13414_ok,t13415_ok,t13416_ok,t13417_ok,t13418_ok,t13419_ok]
  decide +kernel
def t4344 : CertTree := (.branch false t13408 [(0,t13409),(2,t13410),(4,t13411),(7,t13412),(8,t13413)])
theorem t4344_ok : checkTreeNode 11 72 6 [0,1,0,3,0,4,5,0,0,2] [] [] t4344 = true := by
  dsimp only [t4344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13408_ok,t13409_ok,t13410_ok,t13411_ok,t13412_ok,t13413_ok]
  decide +kernel
def t4343 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t4343_ok : checkTreeNode 11 72 6 [0,1,0,3,5,4,0,0,0,2] [] [] t4343 = true := by
  decide +kernel
def t4342 : CertTree := (.dual 9999 [(833,p 0x1555524e61e314818a30a5109),(417,p 0xaaa990730d18a40c5189),(208,p 0xaaa88e730d14a40a5189),(625,p 0x29290e7383),(3542,p 0x3)] [])
theorem t4342_ok : checkTreeNode 11 72 6 [0,1,5,3,0,4,0,0,0,2] [] [] t4342 = true := by
  decide +kernel
def t4341 : CertTree := (.advance 0 2 t13407)
theorem t4341_ok : checkTreeNode 11 72 6 [5,1,0,3,0,4,0,0,0,2] [] [] t4341 = true := by
  dsimp only [t4341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13407_ok]
  decide +kernel
def t4340 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44729068a310b),(2,p 0x2aaaa41cc3c62905883109),(2,p 0x2aa9e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t4340_ok : checkTreeNode 11 72 6 [0,1,0,3,0,4,0,0,0,2] [5] [] t4340 = true := by
  decide +kernel
def t1092 : CertTree := (.branch false t4340 [(0,t4341),(2,t4342),(4,t4343),(6,t4344),(7,t4345),(8,t4346)])
theorem t1092_ok : checkTreeNode 11 72 5 [0,1,0,3,0,4,0,0,0,2] [] [] t1092 = true := by
  dsimp only [t1092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4340_ok,t4341_ok,t4342_ok,t4343_ok,t4344_ok,t4345_ok,t4346_ok]
  decide +kernel
end Pure11L72
