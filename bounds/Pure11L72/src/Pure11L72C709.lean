import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228924 : CertTree := (.conflictDup 2 5 5 9)
theorem t228924_ok : checkTreeNode 11 72 17 [1,4,16,7,6,15,3,9,2,8] [] [] t228924 = true := by
  decide +kernel
def t228923 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228923_ok : checkTreeNode 11 72 17 [1,4,0,7,6,15,3,9,2,8] [16] [] t228923 = true := by
  decide +kernel
def t226614 : CertTree := (.conflictDup 2 5 7 10)
theorem t226614_ok : checkTreeNode 11 72 16 [1,4,8,10,6,11,3,15,2,7] [] [] t226614 = true := by
  decide +kernel
def t226613 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226613_ok : checkTreeNode 11 72 16 [1,4,8,10,6,11,3,0,2,7] [15] [] t226613 = true := by
  decide +kernel
def t226612 : CertTree := (.branch false t228923 [(2,t228924)])
theorem t226612_ok : checkTreeNode 11 72 16 [1,4,0,7,6,15,3,9,2,8] [] [] t226612 = true := by
  dsimp only [t226612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228923_ok,t228924_ok]
  decide +kernel
def t226611 : CertTree := (.conflictDup 1 3 7 10)
theorem t226611_ok : checkTreeNode 11 72 16 [1,4,15,7,6,0,3,9,2,8] [] [] t226611 = true := by
  decide +kernel
def t226610 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t226610_ok : checkTreeNode 11 72 16 [1,4,0,7,6,0,3,9,2,8] [15] [] t226610 = true := by
  decide +kernel
def t226609 : CertTree := (.conflictDup 4 6 6 10)
theorem t226609_ok : checkTreeNode 11 72 16 [1,4,0,6,7,15,3,9,2,8] [] [] t226609 = true := by
  decide +kernel
def t226608 : CertTree := (.conflictDup 1 3 7 10)
theorem t226608_ok : checkTreeNode 11 72 16 [1,4,15,6,7,0,3,9,2,8] [] [] t226608 = true := by
  decide +kernel
def t226607 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t226607_ok : checkTreeNode 11 72 16 [1,4,0,6,7,0,3,9,2,8] [15] [] t226607 = true := by
  decide +kernel
def t222108 : CertTree := (.branch false t226613 [(7,t226614)])
theorem t222108_ok : checkTreeNode 11 72 15 [1,4,8,10,6,11,3,0,2,7] [] [] t222108 = true := by
  dsimp only [t222108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226613_ok,t226614_ok]
  decide +kernel
def t222107 : CertTree := (.branch false t226610 [(2,t226611),(5,t226612)])
theorem t222107_ok : checkTreeNode 11 72 15 [1,4,0,7,6,0,3,9,2,8] [] [] t222107 = true := by
  dsimp only [t222107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226610_ok,t226611_ok,t226612_ok]
  decide +kernel
def t222106 : CertTree := (.branch false t226607 [(2,t226608),(5,t226609)])
theorem t222106_ok : checkTreeNode 11 72 15 [1,4,0,6,7,0,3,9,2,8] [] [] t222106 = true := by
  dsimp only [t222106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226607_ok,t226608_ok,t226609_ok]
  decide +kernel
def t222105 : CertTree := (.conflictDup 0 4 7 10)
theorem t222105_ok : checkTreeNode 11 72 15 [1,4,6,12,8,13,3,14,2,7] [] [] t222105 = true := by
  decide +kernel
def t222104 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222104_ok : checkTreeNode 11 72 15 [1,4,6,12,8,13,3,0,2,7] [14] [] t222104 = true := by
  decide +kernel
def t211625 : CertTree := (.advance 5 7 t222108)
theorem t211625_ok : checkTreeNode 11 72 14 [1,4,8,10,6,11,3,0,2,7] [] [] t211625 = true := by
  dsimp only [t211625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222108_ok]
  decide +kernel
def t211624 : CertTree := (.advance 6 9 t222107)
theorem t211624_ok : checkTreeNode 11 72 14 [1,4,0,7,6,0,3,9,2,8] [] [] t211624 = true := by
  dsimp only [t211624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222107_ok]
  decide +kernel
def t211623 : CertTree := (.advance 6 9 t222106)
theorem t211623_ok : checkTreeNode 11 72 14 [1,4,0,6,7,0,3,9,2,8] [] [] t211623 = true := by
  dsimp only [t211623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222106_ok]
  decide +kernel
def t211622 : CertTree := (.conflictDup 5 7 7 9)
theorem t211622_ok : checkTreeNode 11 72 14 [1,4,6,0,8,12,3,13,2,7] [] [] t211622 = true := by
  decide +kernel
def t211621 : CertTree := (.conflictDup 1 4 4 7)
theorem t211621_ok : checkTreeNode 11 72 14 [1,4,6,13,8,12,3,0,2,7] [] [] t211621 = true := by
  decide +kernel
def t211620 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t211620_ok : checkTreeNode 11 72 14 [1,4,6,0,8,12,3,0,2,7] [13] [] t211620 = true := by
  decide +kernel
def t211619 : CertTree := (.conflictDup 1 4 7 10)
theorem t211619_ok : checkTreeNode 11 72 14 [1,4,6,12,8,0,3,13,2,7] [] [] t211619 = true := by
  decide +kernel
def t211618 : CertTree := (.branch false t222104 [(7,t222105)])
theorem t211618_ok : checkTreeNode 11 72 14 [1,4,6,12,8,13,3,0,2,7] [] [] t211618 = true := by
  dsimp only [t211618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222104_ok,t222105_ok]
  decide +kernel
def t211617 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t211617_ok : checkTreeNode 11 72 14 [1,4,6,12,8,0,3,0,2,7] [13] [] t211617 = true := by
  decide +kernel
def t190978 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t190978_ok : checkTreeNode 11 72 13 [1,4,0,11,7,6,3,12,2,8] [] [] t190978 = true := by
  decide +kernel
def t190977 : CertTree := (.conflictDup 1 3 4 7)
theorem t190977_ok : checkTreeNode 11 72 13 [1,4,12,11,7,6,3,0,2,8] [] [] t190977 = true := by
  decide +kernel
def t190976 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190976_ok : checkTreeNode 11 72 13 [1,4,0,11,7,6,3,0,2,8] [12] [] t190976 = true := by
  decide +kernel
def t190975 : CertTree := (.conflictDup 4 6 6 9)
theorem t190975_ok : checkTreeNode 11 72 13 [1,4,0,7,11,6,3,12,2,8] [] [] t190975 = true := by
  decide +kernel
def t190974 : CertTree := (.conflictDup 0 3 4 6)
theorem t190974_ok : checkTreeNode 11 72 13 [1,4,12,7,11,6,3,0,2,8] [] [] t190974 = true := by
  decide +kernel
def t190973 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190973_ok : checkTreeNode 11 72 13 [1,4,0,7,11,6,3,0,2,8] [12] [] t190973 = true := by
  decide +kernel
def t190972 : CertTree := (.conflictDup 1 4 7 10)
theorem t190972_ok : checkTreeNode 11 72 13 [1,4,11,7,0,6,3,12,2,8] [] [] t190972 = true := by
  decide +kernel
def t190971 : CertTree := (.conflictDup 2 4 4 6)
theorem t190971_ok : checkTreeNode 11 72 13 [1,4,11,7,12,6,3,0,2,8] [] [] t190971 = true := by
  decide +kernel
def t190970 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190970_ok : checkTreeNode 11 72 13 [1,4,11,7,0,6,3,0,2,8] [12] [] t190970 = true := by
  decide +kernel
def t190969 : CertTree := (.conflictDup 4 6 7 9)
theorem t190969_ok : checkTreeNode 11 72 13 [1,4,0,10,6,8,3,12,2,7] [] [] t190969 = true := by
  decide +kernel
def t190968 : CertTree := (.conflictDup 0 3 4 7)
theorem t190968_ok : checkTreeNode 11 72 13 [1,4,12,10,6,8,3,0,2,7] [] [] t190968 = true := by
  decide +kernel
def t190967 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190967_ok : checkTreeNode 11 72 13 [1,4,0,10,6,8,3,0,2,7] [12] [] t190967 = true := by
  decide +kernel
def t190966 : CertTree := (.advance 0 3 t211625)
theorem t190966_ok : checkTreeNode 11 72 13 [1,4,8,10,6,11,3,0,2,7] [] [] t190966 = true := by
  dsimp only [t190966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211625_ok]
  decide +kernel
def t190965 : CertTree := (.conflictDup 3 5 7 9)
theorem t190965_ok : checkTreeNode 11 72 13 [1,4,0,8,6,7,3,12,2,9] [] [] t190965 = true := by
  decide +kernel
def t190964 : CertTree := (.conflictDup 1 3 4 7)
theorem t190964_ok : checkTreeNode 11 72 13 [1,4,12,8,6,7,3,0,2,9] [] [] t190964 = true := by
  decide +kernel
def t190963 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190963_ok : checkTreeNode 11 72 13 [1,4,0,8,6,7,3,0,2,9] [12] [] t190963 = true := by
  decide +kernel
def t190962 : CertTree := (.advance 3 5 t211624)
theorem t190962_ok : checkTreeNode 11 72 13 [1,4,0,7,6,0,3,9,2,8] [] [] t190962 = true := by
  dsimp only [t190962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211624_ok]
  decide +kernel
def t190961 : CertTree := (.conflictDup 4 7 7 10)
theorem t190961_ok : checkTreeNode 11 72 13 [1,4,0,6,10,8,3,12,2,7] [] [] t190961 = true := by
  decide +kernel
def t190960 : CertTree := (.conflictDup 2 4 4 6)
theorem t190960_ok : checkTreeNode 11 72 13 [1,4,12,6,10,8,3,0,2,7] [] [] t190960 = true := by
  decide +kernel
def t190959 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t190959_ok : checkTreeNode 11 72 13 [1,4,0,6,10,8,3,0,2,7] [12] [] t190959 = true := by
  decide +kernel
def t190958 : CertTree := (.conflictDup 0 4 7 10)
theorem t190958_ok : checkTreeNode 11 72 13 [1,4,10,6,0,8,3,12,2,7] [] [] t190958 = true := by
  decide +kernel
def t190957 : CertTree := (.conflictDup 1 4 4 6)
theorem t190957_ok : checkTreeNode 11 72 13 [1,4,10,6,12,8,3,0,2,7] [] [] t190957 = true := by
  decide +kernel
def t190956 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t190956_ok : checkTreeNode 11 72 13 [1,4,10,6,0,8,3,0,2,7] [12] [] t190956 = true := by
  decide +kernel
def t190955 : CertTree := (.conflictDup 3 5 7 9)
theorem t190955_ok : checkTreeNode 11 72 13 [1,4,0,6,8,7,3,12,2,9] [] [] t190955 = true := by
  decide +kernel
def t190954 : CertTree := (.conflictDup 2 4 4 7)
theorem t190954_ok : checkTreeNode 11 72 13 [1,4,12,6,8,7,3,0,2,9] [] [] t190954 = true := by
  decide +kernel
def t190953 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190953_ok : checkTreeNode 11 72 13 [1,4,0,6,8,7,3,0,2,9] [12] [] t190953 = true := by
  decide +kernel
def t190952 : CertTree := (.advance 3 5 t211623)
theorem t190952_ok : checkTreeNode 11 72 13 [1,4,0,6,7,0,3,9,2,8] [] [] t190952 = true := by
  dsimp only [t190952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211623_ok]
  decide +kernel
def t190951 : CertTree := (.dual 2 [(1,p 0x1cc6122106)] [])
theorem t190951_ok : checkTreeNode 11 72 13 [1,4,6,0,8,0,3,12,2,7] [] [] t190951 = true := by
  decide +kernel
def t190950 : CertTree := (.branch false t211620 [(3,t211621),(7,t211622)])
theorem t190950_ok : checkTreeNode 11 72 13 [1,4,6,0,8,12,3,0,2,7] [] [] t190950 = true := by
  dsimp only [t190950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211620_ok,t211621_ok,t211622_ok]
  decide +kernel
def t190949 : CertTree := (.branch false t211617 [(5,t211618),(7,t211619)])
theorem t190949_ok : checkTreeNode 11 72 13 [1,4,6,12,8,0,3,0,2,7] [] [] t190949 = true := by
  dsimp only [t190949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211617_ok,t211618_ok,t211619_ok]
  decide +kernel
def t190948 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t190948_ok : checkTreeNode 11 72 13 [1,4,6,0,8,0,3,0,2,7] [12] [] t190948 = true := by
  decide +kernel
def t161315 : CertTree := (.conflictDup 4 6 7 9)
theorem t161315_ok : checkTreeNode 11 72 12 [1,4,0,0,7,6,3,11,2,8] [] [] t161315 = true := by
  decide +kernel
def t161314 : CertTree := (.branch false t190976 [(2,t190977),(7,t190978)])
theorem t161314_ok : checkTreeNode 11 72 12 [1,4,0,11,7,6,3,0,2,8] [] [] t161314 = true := by
  dsimp only [t161314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190976_ok,t190977_ok,t190978_ok]
  decide +kernel
def t161313 : CertTree := (.conflictDup 0 3 4 7)
theorem t161313_ok : checkTreeNode 11 72 12 [1,4,11,0,7,6,3,0,2,8] [] [] t161313 = true := by
  decide +kernel
def t161312 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t161312_ok : checkTreeNode 11 72 12 [1,4,0,0,7,6,3,0,2,8] [11] [] t161312 = true := by
  decide +kernel
def t161311 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t161311_ok : checkTreeNode 11 72 12 [1,4,0,7,0,6,3,11,2,8] [] [] t161311 = true := by
  decide +kernel
def t161310 : CertTree := (.branch false t190973 [(2,t190974),(7,t190975)])
theorem t161310_ok : checkTreeNode 11 72 12 [1,4,0,7,11,6,3,0,2,8] [] [] t161310 = true := by
  dsimp only [t161310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190973_ok,t190974_ok,t190975_ok]
  decide +kernel
def t161309 : CertTree := (.branch false t190970 [(4,t190971),(7,t190972)])
theorem t161309_ok : checkTreeNode 11 72 12 [1,4,11,7,0,6,3,0,2,8] [] [] t161309 = true := by
  dsimp only [t161309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190970_ok,t190971_ok,t190972_ok]
  decide +kernel
def t161308 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t161308_ok : checkTreeNode 11 72 12 [1,4,0,7,0,6,3,0,2,8] [11] [] t161308 = true := by
  decide +kernel
def t161307 : CertTree := (.branch false t190967 [(2,t190968),(7,t190969)])
theorem t161307_ok : checkTreeNode 11 72 12 [1,4,0,10,6,8,3,0,2,7] [] [] t161307 = true := by
  dsimp only [t161307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190967_ok,t190968_ok,t190969_ok]
  decide +kernel
def t161306 : CertTree := (.conflictDup 3 5 5 7)
theorem t161306_ok : checkTreeNode 11 72 12 [1,4,0,8,6,11,3,10,2,7] [] [] t161306 = true := by
  decide +kernel
def t161305 : CertTree := (.conflictDup 2 4 7 10)
theorem t161305_ok : checkTreeNode 11 72 12 [1,4,11,8,6,0,3,10,2,7] [] [] t161305 = true := by
  decide +kernel
def t161304 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t161304_ok : checkTreeNode 11 72 12 [1,4,0,8,6,0,3,10,2,7] [11] [] t161304 = true := by
  decide +kernel
def t161303 : CertTree := (.conflictDup 5 7 7 9)
theorem t161303_ok : checkTreeNode 11 72 12 [1,4,0,8,6,10,3,11,2,7] [] [] t161303 = true := by
  decide +kernel
def t161302 : CertTree := (.conflictDup 2 4 4 7)
theorem t161302_ok : checkTreeNode 11 72 12 [1,4,11,8,6,10,3,0,2,7] [] [] t161302 = true := by
  decide +kernel
def t161301 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t161301_ok : checkTreeNode 11 72 12 [1,4,0,8,6,10,3,0,2,7] [11] [] t161301 = true := by
  decide +kernel
def t161300 : CertTree := (.conflictDup 0 3 7 9)
theorem t161300_ok : checkTreeNode 11 72 12 [1,4,8,10,6,0,3,11,2,7] [] [] t161300 = true := by
  decide +kernel
def t161299 : CertTree := (.advance 1 3 t190966)
theorem t161299_ok : checkTreeNode 11 72 12 [1,4,8,10,6,11,3,0,2,7] [] [] t161299 = true := by
  dsimp only [t161299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190966_ok]
  decide +kernel
def t161298 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161298_ok : checkTreeNode 11 72 12 [1,4,8,10,6,0,3,0,2,7] [11] [] t161298 = true := by
  decide +kernel
def t161297 : CertTree := (.branch false t190963 [(2,t190964),(7,t190965)])
theorem t161297_ok : checkTreeNode 11 72 12 [1,4,0,8,6,7,3,0,2,9] [] [] t161297 = true := by
  dsimp only [t161297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190963_ok,t190964_ok,t190965_ok]
  decide +kernel
def t161296 : CertTree := (.advance 6 8 t190962)
theorem t161296_ok : checkTreeNode 11 72 12 [1,4,0,7,6,0,3,9,2,8] [] [] t161296 = true := by
  dsimp only [t161296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190962_ok]
  decide +kernel
def t161295 : CertTree := (.conflictDup 3 5 7 9)
theorem t161295_ok : checkTreeNode 11 72 12 [1,4,0,7,6,9,3,11,2,8] [] [] t161295 = true := by
  decide +kernel
def t161294 : CertTree := (.conflictDup 2 4 4 7)
theorem t161294_ok : checkTreeNode 11 72 12 [1,4,11,7,6,9,3,0,2,8] [] [] t161294 = true := by
  decide +kernel
def t161293 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t161293_ok : checkTreeNode 11 72 12 [1,4,0,7,6,9,3,0,2,8] [11] [] t161293 = true := by
  decide +kernel
def t161292 : CertTree := (.branch false t190959 [(2,t190960),(7,t190961)])
theorem t161292_ok : checkTreeNode 11 72 12 [1,4,0,6,10,8,3,0,2,7] [] [] t161292 = true := by
  dsimp only [t161292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190959_ok,t190960_ok,t190961_ok]
  decide +kernel
def t161291 : CertTree := (.branch false t190956 [(4,t190957),(7,t190958)])
theorem t161291_ok : checkTreeNode 11 72 12 [1,4,10,6,0,8,3,0,2,7] [] [] t161291 = true := by
  dsimp only [t161291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190956_ok,t190957_ok,t190958_ok]
  decide +kernel
def t161290 : CertTree := (.conflictDup 4 6 7 10)
theorem t161290_ok : checkTreeNode 11 72 12 [1,4,0,6,8,11,3,10,2,7] [] [] t161290 = true := by
  decide +kernel
def t161289 : CertTree := (.conflictDup 0 4 6 10)
theorem t161289_ok : checkTreeNode 11 72 12 [1,4,11,6,8,0,3,10,2,7] [] [] t161289 = true := by
  decide +kernel
def t161288 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t161288_ok : checkTreeNode 11 72 12 [1,4,0,6,8,0,3,10,2,7] [11] [] t161288 = true := by
  decide +kernel
def t161287 : CertTree := (.conflictDup 5 7 7 9)
theorem t161287_ok : checkTreeNode 11 72 12 [1,4,0,6,8,10,3,11,2,7] [] [] t161287 = true := by
  decide +kernel
def t161286 : CertTree := (.conflictDup 1 4 4 7)
theorem t161286_ok : checkTreeNode 11 72 12 [1,4,11,6,8,10,3,0,2,7] [] [] t161286 = true := by
  decide +kernel
def t161285 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t161285_ok : checkTreeNode 11 72 12 [1,4,0,6,8,10,3,0,2,7] [11] [] t161285 = true := by
  decide +kernel
def t161284 : CertTree := (.conflictDup 0 3 7 9)
theorem t161284_ok : checkTreeNode 11 72 12 [1,4,8,6,10,0,3,11,2,7] [] [] t161284 = true := by
  decide +kernel
def t161283 : CertTree := (.conflictDup 2 4 5 7)
theorem t161283_ok : checkTreeNode 11 72 12 [1,4,8,6,10,11,3,0,2,7] [] [] t161283 = true := by
  decide +kernel
def t161282 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161282_ok : checkTreeNode 11 72 12 [1,4,8,6,10,0,3,0,2,7] [11] [] t161282 = true := by
  decide +kernel
def t161281 : CertTree := (.branch false t190953 [(2,t190954),(7,t190955)])
theorem t161281_ok : checkTreeNode 11 72 12 [1,4,0,6,8,7,3,0,2,9] [] [] t161281 = true := by
  dsimp only [t161281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190953_ok,t190954_ok,t190955_ok]
  decide +kernel
def t161280 : CertTree := (.advance 6 8 t190952)
theorem t161280_ok : checkTreeNode 11 72 12 [1,4,0,6,7,0,3,9,2,8] [] [] t161280 = true := by
  dsimp only [t161280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190952_ok]
  decide +kernel
def t161279 : CertTree := (.conflictDup 3 5 7 9)
theorem t161279_ok : checkTreeNode 11 72 12 [1,4,0,6,7,9,3,11,2,8] [] [] t161279 = true := by
  decide +kernel
def t161278 : CertTree := (.conflictDup 0 3 4 6)
theorem t161278_ok : checkTreeNode 11 72 12 [1,4,11,6,7,9,3,0,2,8] [] [] t161278 = true := by
  decide +kernel
def t161277 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t161277_ok : checkTreeNode 11 72 12 [1,4,0,6,7,9,3,0,2,8] [11] [] t161277 = true := by
  decide +kernel
def t161276 : CertTree := (.branch false t190948 [(3,t190949),(5,t190950),(7,t190951)])
theorem t161276_ok : checkTreeNode 11 72 12 [1,4,6,0,8,0,3,0,2,7] [] [] t161276 = true := by
  dsimp only [t161276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190948_ok,t190949_ok,t190950_ok,t190951_ok]
  decide +kernel
def t124958 : CertTree := (.branch false t161312 [(2,t161313),(3,t161314),(7,t161315)])
theorem t124958_ok : checkTreeNode 11 72 11 [1,4,0,0,7,6,3,0,2,8] [] [] t124958 = true := by
  dsimp only [t124958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161312_ok,t161313_ok,t161314_ok,t161315_ok]
  decide +kernel
def t124957 : CertTree := (.branch false t161308 [(2,t161309),(4,t161310),(7,t161311)])
theorem t124957_ok : checkTreeNode 11 72 11 [1,4,0,7,0,6,3,0,2,8] [] [] t124957 = true := by
  dsimp only [t124957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161308_ok,t161309_ok,t161310_ok,t161311_ok]
  decide +kernel
def t124956 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t124956_ok : checkTreeNode 11 72 11 [1,4,0,0,6,8,3,10,2,7] [] [] t124956 = true := by
  decide +kernel
def t124955 : CertTree := (.advance 5 7 t161307)
theorem t124955_ok : checkTreeNode 11 72 11 [1,4,0,10,6,8,3,0,2,7] [] [] t124955 = true := by
  dsimp only [t124955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161307_ok]
  decide +kernel
def t124954 : CertTree := (.conflictDup 1 3 4 6)
theorem t124954_ok : checkTreeNode 11 72 11 [1,4,10,0,6,8,3,0,2,7] [] [] t124954 = true := by
  decide +kernel
def t124953 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t124953_ok : checkTreeNode 11 72 11 [1,4,0,0,6,8,3,0,2,7] [10] [] t124953 = true := by
  decide +kernel
def t124952 : CertTree := (.branch false t161304 [(2,t161305),(5,t161306)])
theorem t124952_ok : checkTreeNode 11 72 11 [1,4,0,8,6,0,3,10,2,7] [] [] t124952 = true := by
  dsimp only [t124952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161304_ok,t161305_ok,t161306_ok]
  decide +kernel
def t124951 : CertTree := (.branch false t161301 [(2,t161302),(7,t161303)])
theorem t124951_ok : checkTreeNode 11 72 11 [1,4,0,8,6,10,3,0,2,7] [] [] t124951 = true := by
  dsimp only [t124951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161301_ok,t161302_ok,t161303_ok]
  decide +kernel
def t124950 : CertTree := (.conflictDup 1 3 3 5)
theorem t124950_ok : checkTreeNode 11 72 11 [1,4,10,8,6,0,3,0,2,7] [] [] t124950 = true := by
  decide +kernel
def t124949 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t124949_ok : checkTreeNode 11 72 11 [1,4,0,8,6,0,3,0,2,7] [10] [] t124949 = true := by
  decide +kernel
def t124948 : CertTree := (.conflictDup 1 3 7 9)
theorem t124948_ok : checkTreeNode 11 72 11 [1,4,8,0,6,0,3,10,2,7] [] [] t124948 = true := by
  decide +kernel
def t124947 : CertTree := (.conflictDup 0 3 5 7)
theorem t124947_ok : checkTreeNode 11 72 11 [1,4,8,0,6,10,3,0,2,7] [] [] t124947 = true := by
  decide +kernel
def t124946 : CertTree := (.branch false t161298 [(5,t161299),(7,t161300)])
theorem t124946_ok : checkTreeNode 11 72 11 [1,4,8,10,6,0,3,0,2,7] [] [] t124946 = true := by
  dsimp only [t124946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161298_ok,t161299_ok,t161300_ok]
  decide +kernel
def t124945 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t124945_ok : checkTreeNode 11 72 11 [1,4,8,0,6,0,3,0,2,7] [10] [] t124945 = true := by
  decide +kernel
def t124944 : CertTree := (.advance 8 10 t161297)
theorem t124944_ok : checkTreeNode 11 72 11 [1,4,0,8,6,7,3,0,2,9] [] [] t124944 = true := by
  dsimp only [t124944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161297_ok]
  decide +kernel
def t124943 : CertTree := (.advance 7 9 t161296)
theorem t124943_ok : checkTreeNode 11 72 11 [1,4,0,7,6,0,3,9,2,8] [] [] t124943 = true := by
  dsimp only [t124943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161296_ok]
  decide +kernel
def t124942 : CertTree := (.branch false t161293 [(2,t161294),(7,t161295)])
theorem t124942_ok : checkTreeNode 11 72 11 [1,4,0,7,6,9,3,0,2,8] [] [] t124942 = true := by
  dsimp only [t124942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161293_ok,t161294_ok,t161295_ok]
  decide +kernel
def t124941 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t124941_ok : checkTreeNode 11 72 11 [1,4,0,6,0,8,3,10,2,7] [] [] t124941 = true := by
  decide +kernel
def t124940 : CertTree := (.advance 5 7 t161292)
theorem t124940_ok : checkTreeNode 11 72 11 [1,4,0,6,10,8,3,0,2,7] [] [] t124940 = true := by
  dsimp only [t124940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161292_ok]
  decide +kernel
def t124939 : CertTree := (.advance 5 7 t161291)
theorem t124939_ok : checkTreeNode 11 72 11 [1,4,10,6,0,8,3,0,2,7] [] [] t124939 = true := by
  dsimp only [t124939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161291_ok]
  decide +kernel
def t124938 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t124938_ok : checkTreeNode 11 72 11 [1,4,0,6,0,8,3,0,2,7] [10] [] t124938 = true := by
  decide +kernel
def t124937 : CertTree := (.branch false t161288 [(2,t161289),(5,t161290)])
theorem t124937_ok : checkTreeNode 11 72 11 [1,4,0,6,8,0,3,10,2,7] [] [] t124937 = true := by
  dsimp only [t124937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161288_ok,t161289_ok,t161290_ok]
  decide +kernel
def t124936 : CertTree := (.branch false t161285 [(2,t161286),(7,t161287)])
theorem t124936_ok : checkTreeNode 11 72 11 [1,4,0,6,8,10,3,0,2,7] [] [] t124936 = true := by
  dsimp only [t124936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161285_ok,t161286_ok,t161287_ok]
  decide +kernel
def t124935 : CertTree := (.conflictDup 1 3 3 5)
theorem t124935_ok : checkTreeNode 11 72 11 [1,4,10,6,8,0,3,0,2,7] [] [] t124935 = true := by
  decide +kernel
def t124934 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t124934_ok : checkTreeNode 11 72 11 [1,4,0,6,8,0,3,0,2,7] [10] [] t124934 = true := by
  decide +kernel
def t124933 : CertTree := (.conflictDup 0 4 7 10)
theorem t124933_ok : checkTreeNode 11 72 11 [1,4,8,6,0,0,3,10,2,7] [] [] t124933 = true := by
  decide +kernel
def t124932 : CertTree := (.conflictDup 0 3 5 7)
theorem t124932_ok : checkTreeNode 11 72 11 [1,4,8,6,0,10,3,0,2,7] [] [] t124932 = true := by
  decide +kernel
def t124931 : CertTree := (.branch false t161282 [(5,t161283),(7,t161284)])
theorem t124931_ok : checkTreeNode 11 72 11 [1,4,8,6,10,0,3,0,2,7] [] [] t124931 = true := by
  dsimp only [t124931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161282_ok,t161283_ok,t161284_ok]
  decide +kernel
def t124930 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t124930_ok : checkTreeNode 11 72 11 [1,4,8,6,0,0,3,0,2,7] [10] [] t124930 = true := by
  decide +kernel
def t124929 : CertTree := (.advance 8 10 t161281)
theorem t124929_ok : checkTreeNode 11 72 11 [1,4,0,6,8,7,3,0,2,9] [] [] t124929 = true := by
  dsimp only [t124929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161281_ok]
  decide +kernel
def t124928 : CertTree := (.advance 7 9 t161280)
theorem t124928_ok : checkTreeNode 11 72 11 [1,4,0,6,7,0,3,9,2,8] [] [] t124928 = true := by
  dsimp only [t124928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161280_ok]
  decide +kernel
def t124927 : CertTree := (.branch false t161277 [(2,t161278),(7,t161279)])
theorem t124927_ok : checkTreeNode 11 72 11 [1,4,0,6,7,9,3,0,2,8] [] [] t124927 = true := by
  dsimp only [t124927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161277_ok,t161278_ok,t161279_ok]
  decide +kernel
def t124926 : CertTree := (.advance 0 3 t161276)
theorem t124926_ok : checkTreeNode 11 72 11 [1,4,6,0,8,0,3,0,2,7] [] [] t124926 = true := by
  dsimp only [t124926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161276_ok]
  decide +kernel
def t86048 : CertTree := (.advance 8 10 t124958)
theorem t86048_ok : checkTreeNode 11 72 10 [1,4,0,0,7,6,3,0,2,8] [] [] t86048 = true := by
  dsimp only [t86048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124958_ok]
  decide +kernel
def t86047 : CertTree := (.advance 8 10 t124957)
theorem t86047_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,3,0,2,8] [] [] t86047 = true := by
  dsimp only [t86047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124957_ok]
  decide +kernel
def t86046 : CertTree := (.branch false t124953 [(2,t124954),(3,t124955),(7,t124956)])
theorem t86046_ok : checkTreeNode 11 72 10 [1,4,0,0,6,8,3,0,2,7] [] [] t86046 = true := by
  dsimp only [t86046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124953_ok,t124954_ok,t124955_ok,t124956_ok]
  decide +kernel
def t86045 : CertTree := (.branch false t124949 [(2,t124950),(5,t124951),(7,t124952)])
theorem t86045_ok : checkTreeNode 11 72 10 [1,4,0,8,6,0,3,0,2,7] [] [] t86045 = true := by
  dsimp only [t86045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124949_ok,t124950_ok,t124951_ok,t124952_ok]
  decide +kernel
def t86044 : CertTree := (.branch false t124945 [(3,t124946),(5,t124947),(7,t124948)])
theorem t86044_ok : checkTreeNode 11 72 10 [1,4,8,0,6,0,3,0,2,7] [] [] t86044 = true := by
  dsimp only [t86044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124945_ok,t124946_ok,t124947_ok,t124948_ok]
  decide +kernel
def t86043 : CertTree := (.advance 5 7 t124944)
theorem t86043_ok : checkTreeNode 11 72 10 [1,4,0,8,6,7,3,0,2,9] [] [] t86043 = true := by
  dsimp only [t86043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124944_ok]
  decide +kernel
def t86042 : CertTree := (.conflictDup 3 5 6 9)
theorem t86042_ok : checkTreeNode 11 72 10 [1,4,0,8,6,7,3,9,2,0] [] [] t86042 = true := by
  decide +kernel
def t86041 : CertTree := (.conflictDup 1 3 4 6)
theorem t86041_ok : checkTreeNode 11 72 10 [1,4,9,8,6,7,3,0,2,0] [] [] t86041 = true := by
  decide +kernel
def t86040 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t86040_ok : checkTreeNode 11 72 10 [1,4,0,8,6,7,3,0,2,0] [9] [] t86040 = true := by
  decide +kernel
def t86039 : CertTree := (.advance 8 10 t124943)
theorem t86039_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,3,9,2,8] [] [] t86039 = true := by
  dsimp only [t86039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124943_ok]
  decide +kernel
def t86038 : CertTree := (.advance 8 10 t124942)
theorem t86038_ok : checkTreeNode 11 72 10 [1,4,0,7,6,9,3,0,2,8] [] [] t86038 = true := by
  dsimp only [t86038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124942_ok]
  decide +kernel
def t86037 : CertTree := (.conflictDup 1 3 3 5)
theorem t86037_ok : checkTreeNode 11 72 10 [1,4,9,7,6,0,3,0,2,8] [] [] t86037 = true := by
  decide +kernel
def t86036 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t86036_ok : checkTreeNode 11 72 10 [1,4,0,7,6,0,3,0,2,8] [9] [] t86036 = true := by
  decide +kernel
def t86035 : CertTree := (.conflictDup 5 7 8 10)
theorem t86035_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,3,0,2,9] [] [] t86035 = true := by
  decide +kernel
def t86034 : CertTree := (.conflictDup 5 7 7 9)
theorem t86034_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,3,9,2,0] [] [] t86034 = true := by
  decide +kernel
def t86033 : CertTree := (.conflictDup 0 3 4 6)
theorem t86033_ok : checkTreeNode 11 72 10 [1,4,9,7,6,8,3,0,2,0] [] [] t86033 = true := by
  decide +kernel
def t86032 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t86032_ok : checkTreeNode 11 72 10 [1,4,0,7,6,8,3,0,2,0] [9] [] t86032 = true := by
  decide +kernel
def t86031 : CertTree := (.conflictDup 1 3 7 9)
theorem t86031_ok : checkTreeNode 11 72 10 [1,4,7,0,6,0,3,9,2,8] [] [] t86031 = true := by
  decide +kernel
def t86030 : CertTree := (.conflictDup 0 3 5 7)
theorem t86030_ok : checkTreeNode 11 72 10 [1,4,7,0,6,9,3,0,2,8] [] [] t86030 = true := by
  decide +kernel
def t86029 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t86029_ok : checkTreeNode 11 72 10 [1,4,7,9,6,0,3,0,2,8] [] [] t86029 = true := by
  decide +kernel
def t86028 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t86028_ok : checkTreeNode 11 72 10 [1,4,7,0,6,0,3,0,2,8] [9] [] t86028 = true := by
  decide +kernel
def t86027 : CertTree := (.branch false t124938 [(2,t124939),(4,t124940),(7,t124941)])
theorem t86027_ok : checkTreeNode 11 72 10 [1,4,0,6,0,8,3,0,2,7] [] [] t86027 = true := by
  dsimp only [t86027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124938_ok,t124939_ok,t124940_ok,t124941_ok]
  decide +kernel
def t86026 : CertTree := (.branch false t124934 [(2,t124935),(5,t124936),(7,t124937)])
theorem t86026_ok : checkTreeNode 11 72 10 [1,4,0,6,8,0,3,0,2,7] [] [] t86026 = true := by
  dsimp only [t86026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124934_ok,t124935_ok,t124936_ok,t124937_ok]
  decide +kernel
def t86025 : CertTree := (.branch false t124930 [(4,t124931),(5,t124932),(7,t124933)])
theorem t86025_ok : checkTreeNode 11 72 10 [1,4,8,6,0,0,3,0,2,7] [] [] t86025 = true := by
  dsimp only [t86025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124930_ok,t124931_ok,t124932_ok,t124933_ok]
  decide +kernel
def t86024 : CertTree := (.advance 5 7 t124929)
theorem t86024_ok : checkTreeNode 11 72 10 [1,4,0,6,8,7,3,0,2,9] [] [] t86024 = true := by
  dsimp only [t86024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124929_ok]
  decide +kernel
def t86023 : CertTree := (.conflictDup 3 5 6 9)
theorem t86023_ok : checkTreeNode 11 72 10 [1,4,0,6,8,7,3,9,2,0] [] [] t86023 = true := by
  decide +kernel
def t86022 : CertTree := (.conflictDup 2 4 4 6)
theorem t86022_ok : checkTreeNode 11 72 10 [1,4,9,6,8,7,3,0,2,0] [] [] t86022 = true := by
  decide +kernel
def t86021 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t86021_ok : checkTreeNode 11 72 10 [1,4,0,6,8,7,3,0,2,0] [9] [] t86021 = true := by
  decide +kernel
def t86020 : CertTree := (.advance 8 10 t124928)
theorem t86020_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,3,9,2,8] [] [] t86020 = true := by
  dsimp only [t86020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124928_ok]
  decide +kernel
def t86019 : CertTree := (.advance 8 10 t124927)
theorem t86019_ok : checkTreeNode 11 72 10 [1,4,0,6,7,9,3,0,2,8] [] [] t86019 = true := by
  dsimp only [t86019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124927_ok]
  decide +kernel
def t86018 : CertTree := (.conflictDup 1 3 3 5)
theorem t86018_ok : checkTreeNode 11 72 10 [1,4,9,6,7,0,3,0,2,8] [] [] t86018 = true := by
  decide +kernel
def t86017 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t86017_ok : checkTreeNode 11 72 10 [1,4,0,6,7,0,3,0,2,8] [9] [] t86017 = true := by
  decide +kernel
def t86016 : CertTree := (.conflictDup 5 7 8 10)
theorem t86016_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,3,0,2,9] [] [] t86016 = true := by
  decide +kernel
def t86015 : CertTree := (.conflictDup 5 7 7 9)
theorem t86015_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,3,9,2,0] [] [] t86015 = true := by
  decide +kernel
def t86014 : CertTree := (.conflictDup 2 4 4 6)
theorem t86014_ok : checkTreeNode 11 72 10 [1,4,9,6,7,8,3,0,2,0] [] [] t86014 = true := by
  decide +kernel
def t86013 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t86013_ok : checkTreeNode 11 72 10 [1,4,0,6,7,8,3,0,2,0] [9] [] t86013 = true := by
  decide +kernel
def t86012 : CertTree := (.advance 1 3 t124926)
theorem t86012_ok : checkTreeNode 11 72 10 [1,4,6,0,8,0,3,0,2,7] [] [] t86012 = true := by
  dsimp only [t86012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124926_ok]
  decide +kernel
def t51650 : CertTree := (.advance 5 7 t86048)
theorem t51650_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,3,0,2,8] [] [] t51650 = true := by
  dsimp only [t51650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86048_ok]
  decide +kernel
def t51649 : CertTree := (.conflictDup 4 6 6 9)
theorem t51649_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,3,8,2,0] [] [] t51649 = true := by
  decide +kernel
def t51648 : CertTree := (.dual 10003 [(455,p 0xa94a495290714830a4144a083c718838c2),(454,p 0x2a529254a41c4a0c2c418820c2),(5455,p 0x5294)] [])
theorem t51648_ok : checkTreeNode 11 72 9 [1,4,0,8,7,6,3,0,2,0] [] [] t51648 = true := by
  decide +kernel
def t51647 : CertTree := (.conflictDup 0 3 4 6)
theorem t51647_ok : checkTreeNode 11 72 9 [1,4,8,0,7,6,3,0,2,0] [] [] t51647 = true := by
  decide +kernel
def t51646 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t51646_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,3,0,2,0] [8] [] t51646 = true := by
  decide +kernel
def t51645 : CertTree := (.advance 5 7 t86047)
theorem t51645_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,3,0,2,8] [] [] t51645 = true := by
  dsimp only [t51645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86047_ok]
  decide +kernel
def t51644 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51644_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,3,8,2,0] [] [] t51644 = true := by
  decide +kernel
def t51643 : CertTree := (.dual 10003 [(455,p 0xa94a495290714830a4144a083c718838c2),(454,p 0x2a529254a41c4a0c2c418820c2),(5455,p 0x5294)] [])
theorem t51643_ok : checkTreeNode 11 72 9 [1,4,0,7,8,6,3,0,2,0] [] [] t51643 = true := by
  decide +kernel
def t51642 : CertTree := (.dual 5 [(1,p 0x152949264a0e21061e3148),(3,p 0x5294)] [])
theorem t51642_ok : checkTreeNode 11 72 9 [1,4,8,7,0,6,3,0,2,0] [] [] t51642 = true := by
  decide +kernel
def t51641 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51641_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,3,0,2,0] [8] [] t51641 = true := by
  decide +kernel
def t51640 : CertTree := (.dual 10000 [(3333,p 0x132107162108),(6667,p 0x162108)] [])
theorem t51640_ok : checkTreeNode 11 72 9 [1,4,7,0,0,6,3,0,2,8] [] [] t51640 = true := by
  decide +kernel
def t51639 : CertTree := (.conflictDup 1 3 6 8)
theorem t51639_ok : checkTreeNode 11 72 9 [1,4,7,0,0,6,3,8,2,0] [] [] t51639 = true := by
  decide +kernel
def t51638 : CertTree := (.dual 10004 [(417,p 0xa94a495290712830941478e41862083102),(1666,p 0xa94a4894202108),(2500,p 0xa94a4884202108)] [])
theorem t51638_ok : checkTreeNode 11 72 9 [1,4,7,0,8,6,3,0,2,0] [] [] t51638 = true := by
  decide +kernel
def t51637 : CertTree := (.dual 4 [(1,p 0xa94a49325071a2948),(1,p 0x54a524294a)] [])
theorem t51637_ok : checkTreeNode 11 72 9 [1,4,7,8,0,6,3,0,2,0] [] [] t51637 = true := by
  decide +kernel
def t51636 : CertTree := (.dual 30 [(1,p 0x1529492a520e29062278c41852082902),(2,p 0x1529492a520e21061e68a41842082102),(2,p 0x2a529229081a2908),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t51636_ok : checkTreeNode 11 72 9 [1,4,7,0,0,6,3,0,2,0] [8] [] t51636 = true := by
  decide +kernel
def t51635 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t51635_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,3,8,2,7] [] [] t51635 = true := by
  decide +kernel
def t51634 : CertTree := (.advance 8 10 t86046)
theorem t51634_ok : checkTreeNode 11 72 9 [1,4,0,0,6,8,3,0,2,7] [] [] t51634 = true := by
  dsimp only [t51634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86046_ok]
  decide +kernel
def t51633 : CertTree := (.advance 8 10 t86045)
theorem t51633_ok : checkTreeNode 11 72 9 [1,4,0,8,6,0,3,0,2,7] [] [] t51633 = true := by
  dsimp only [t51633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86045_ok]
  decide +kernel
def t51632 : CertTree := (.advance 8 10 t86044)
theorem t51632_ok : checkTreeNode 11 72 9 [1,4,8,0,6,0,3,0,2,7] [] [] t51632 = true := by
  dsimp only [t51632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86044_ok]
  decide +kernel
def t51631 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t51631_ok : checkTreeNode 11 72 9 [1,4,0,0,6,0,3,0,2,7] [8] [] t51631 = true := by
  decide +kernel
def t51630 : CertTree := (.conflictDup 5 7 8 10)
theorem t51630_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,3,0,2,8] [] [] t51630 = true := by
  decide +kernel
def t51629 : CertTree := (.conflictDup 5 7 7 9)
theorem t51629_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,3,8,2,0] [] [] t51629 = true := by
  decide +kernel
def t51628 : CertTree := (.branch false t86040 [(2,t86041),(7,t86042),(9,t86043)])
theorem t51628_ok : checkTreeNode 11 72 9 [1,4,0,8,6,7,3,0,2,0] [] [] t51628 = true := by
  dsimp only [t51628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86040_ok,t86041_ok,t86042_ok,t86043_ok]
  decide +kernel
def t51627 : CertTree := (.conflictDup 0 3 4 6)
theorem t51627_ok : checkTreeNode 11 72 9 [1,4,8,0,6,7,3,0,2,0] [] [] t51627 = true := by
  decide +kernel
def t51626 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t51626_ok : checkTreeNode 11 72 9 [1,4,0,0,6,7,3,0,2,0] [8] [] t51626 = true := by
  decide +kernel
def t51625 : CertTree := (.branch false t86036 [(2,t86037),(5,t86038),(7,t86039)])
theorem t51625_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,3,0,2,8] [] [] t51625 = true := by
  dsimp only [t51625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86036_ok,t86037_ok,t86038_ok,t86039_ok]
  decide +kernel
def t51624 : CertTree := (.conflictDup 3 5 6 9)
theorem t51624_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,3,8,2,0] [] [] t51624 = true := by
  decide +kernel
def t51623 : CertTree := (.branch false t86032 [(2,t86033),(7,t86034),(9,t86035)])
theorem t51623_ok : checkTreeNode 11 72 9 [1,4,0,7,6,8,3,0,2,0] [] [] t51623 = true := by
  dsimp only [t51623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86032_ok,t86033_ok,t86034_ok,t86035_ok]
  decide +kernel
def t51622 : CertTree := (.conflictDup 0 3 3 5)
theorem t51622_ok : checkTreeNode 11 72 9 [1,4,8,7,6,0,3,0,2,0] [] [] t51622 = true := by
  decide +kernel
def t51621 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51621_ok : checkTreeNode 11 72 9 [1,4,0,7,6,0,3,0,2,0] [8] [] t51621 = true := by
  decide +kernel
def t51620 : CertTree := (.branch false t86028 [(3,t86029),(5,t86030),(7,t86031)])
theorem t51620_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,3,0,2,8] [] [] t51620 = true := by
  dsimp only [t51620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86028_ok,t86029_ok,t86030_ok,t86031_ok]
  decide +kernel
def t51619 : CertTree := (.conflictDup 1 3 6 8)
theorem t51619_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,3,8,2,0] [] [] t51619 = true := by
  decide +kernel
def t51618 : CertTree := (.conflictDup 1 3 5 7)
theorem t51618_ok : checkTreeNode 11 72 9 [1,4,7,0,6,8,3,0,2,0] [] [] t51618 = true := by
  decide +kernel
def t51617 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c73143988),(666,p 0x1529492a520e4473143988),(4667,p 0x5294)] [])
theorem t51617_ok : checkTreeNode 11 72 9 [1,4,7,8,6,0,3,0,2,0] [] [] t51617 = true := by
  decide +kernel
def t51616 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t51616_ok : checkTreeNode 11 72 9 [1,4,7,0,6,0,3,0,2,0] [8] [] t51616 = true := by
  decide +kernel
def t51615 : CertTree := (.dual 1 [(1,p 0x34529418c6)] [])
theorem t51615_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,3,8,2,7] [] [] t51615 = true := by
  decide +kernel
def t51614 : CertTree := (.advance 8 10 t86027)
theorem t51614_ok : checkTreeNode 11 72 9 [1,4,0,6,0,8,3,0,2,7] [] [] t51614 = true := by
  dsimp only [t51614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86027_ok]
  decide +kernel
def t51613 : CertTree := (.advance 8 10 t86026)
theorem t51613_ok : checkTreeNode 11 72 9 [1,4,0,6,8,0,3,0,2,7] [] [] t51613 = true := by
  dsimp only [t51613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86026_ok]
  decide +kernel
def t51612 : CertTree := (.advance 8 10 t86025)
theorem t51612_ok : checkTreeNode 11 72 9 [1,4,8,6,0,0,3,0,2,7] [] [] t51612 = true := by
  dsimp only [t51612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86025_ok]
  decide +kernel
def t51611 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t51611_ok : checkTreeNode 11 72 9 [1,4,0,6,0,0,3,0,2,7] [8] [] t51611 = true := by
  decide +kernel
def t51610 : CertTree := (.conflictDup 5 7 8 10)
theorem t51610_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,3,0,2,8] [] [] t51610 = true := by
  decide +kernel
def t51609 : CertTree := (.conflictDup 5 7 7 9)
theorem t51609_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,3,8,2,0] [] [] t51609 = true := by
  decide +kernel
def t51608 : CertTree := (.branch false t86021 [(2,t86022),(7,t86023),(9,t86024)])
theorem t51608_ok : checkTreeNode 11 72 9 [1,4,0,6,8,7,3,0,2,0] [] [] t51608 = true := by
  dsimp only [t51608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86021_ok,t86022_ok,t86023_ok,t86024_ok]
  decide +kernel
def t51607 : CertTree := (.dual 4 [(1,p 0xa94a49325071a2948),(1,p 0x54a524294a)] [])
theorem t51607_ok : checkTreeNode 11 72 9 [1,4,8,6,0,7,3,0,2,0] [] [] t51607 = true := by
  decide +kernel
def t51606 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t51606_ok : checkTreeNode 11 72 9 [1,4,0,6,0,7,3,0,2,0] [8] [] t51606 = true := by
  decide +kernel
def t51605 : CertTree := (.branch false t86017 [(2,t86018),(5,t86019),(7,t86020)])
theorem t51605_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,3,0,2,8] [] [] t51605 = true := by
  dsimp only [t51605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86017_ok,t86018_ok,t86019_ok,t86020_ok]
  decide +kernel
def t51604 : CertTree := (.conflictDup 3 5 6 9)
theorem t51604_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,3,8,2,0] [] [] t51604 = true := by
  decide +kernel
def t51603 : CertTree := (.branch false t86013 [(2,t86014),(7,t86015),(9,t86016)])
theorem t51603_ok : checkTreeNode 11 72 9 [1,4,0,6,7,8,3,0,2,0] [] [] t51603 = true := by
  dsimp only [t51603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86013_ok,t86014_ok,t86015_ok,t86016_ok]
  decide +kernel
def t51602 : CertTree := (.conflictDup 0 3 3 5)
theorem t51602_ok : checkTreeNode 11 72 9 [1,4,8,6,7,0,3,0,2,0] [] [] t51602 = true := by
  decide +kernel
def t51601 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51601_ok : checkTreeNode 11 72 9 [1,4,0,6,7,0,3,0,2,0] [8] [] t51601 = true := by
  decide +kernel
def t51600 : CertTree := (.conflictDup 1 3 7 9)
theorem t51600_ok : checkTreeNode 11 72 9 [1,4,6,0,0,0,3,8,2,7] [] [] t51600 = true := by
  decide +kernel
def t51599 : CertTree := (.conflictDup 0 3 5 7)
theorem t51599_ok : checkTreeNode 11 72 9 [1,4,6,0,0,8,3,0,2,7] [] [] t51599 = true := by
  decide +kernel
def t51598 : CertTree := (.advance 8 10 t86012)
theorem t51598_ok : checkTreeNode 11 72 9 [1,4,6,0,8,0,3,0,2,7] [] [] t51598 = true := by
  dsimp only [t51598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86012_ok]
  decide +kernel
def t51597 : CertTree := (.dual 10000 [(909,p 0xa94838f2c52902946),(909,p 0x1525071e294a),(6364,p 0x1a294a)] [])
theorem t51597_ok : checkTreeNode 11 72 9 [1,4,6,8,0,0,3,0,2,7] [] [] t51597 = true := by
  decide +kernel
def t51596 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t51596_ok : checkTreeNode 11 72 9 [1,4,6,0,0,0,3,0,2,7] [8] [] t51596 = true := by
  decide +kernel
def t51595 : CertTree := (.conflictDup 1 3 8 10)
theorem t51595_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,3,0,2,8] [] [] t51595 = true := by
  decide +kernel
def t51594 : CertTree := (.conflictDup 1 3 7 9)
theorem t51594_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,3,8,2,0] [] [] t51594 = true := by
  decide +kernel
def t51593 : CertTree := (.conflictDup 0 3 5 7)
theorem t51593_ok : checkTreeNode 11 72 9 [1,4,6,0,7,8,3,0,2,0] [] [] t51593 = true := by
  decide +kernel
def t51592 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c73143988),(666,p 0x1529492a520e4473143988),(4667,p 0x5294)] [])
theorem t51592_ok : checkTreeNode 11 72 9 [1,4,6,8,7,0,3,0,2,0] [] [] t51592 = true := by
  decide +kernel
def t51591 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t51591_ok : checkTreeNode 11 72 9 [1,4,6,0,7,0,3,0,2,0] [8] [] t51591 = true := by
  decide +kernel
def t26481 : CertTree := (.conflictDup 5 7 8 10)
theorem t26481_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,3,0,2,7] [] [] t26481 = true := by
  decide +kernel
def t26480 : CertTree := (.conflictDup 5 7 7 9)
theorem t26480_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,3,7,2,0] [] [] t26480 = true := by
  decide +kernel
def t26479 : CertTree := (.branch false t51646 [(2,t51647),(3,t51648),(7,t51649),(9,t51650)])
theorem t26479_ok : checkTreeNode 11 72 8 [1,4,0,0,7,6,3,0,2,0] [] [] t26479 = true := by
  dsimp only [t26479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51646_ok,t51647_ok,t51648_ok,t51649_ok,t51650_ok]
  decide +kernel
def t26478 : CertTree := (.branch false t51641 [(2,t51642),(4,t51643),(7,t51644),(9,t51645)])
theorem t26478_ok : checkTreeNode 11 72 8 [1,4,0,7,0,6,3,0,2,0] [] [] t26478 = true := by
  dsimp only [t26478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51641_ok,t51642_ok,t51643_ok,t51644_ok,t51645_ok]
  decide +kernel
def t26477 : CertTree := (.branch false t51636 [(3,t51637),(4,t51638),(7,t51639),(9,t51640)])
theorem t26477_ok : checkTreeNode 11 72 8 [1,4,7,0,0,6,3,0,2,0] [] [] t26477 = true := by
  dsimp only [t26477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51636_ok,t51637_ok,t51638_ok,t51639_ok,t51640_ok]
  decide +kernel
def t26476 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t26476_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,3,0,2,0] [7] [] t26476 = true := by
  decide +kernel
def t26475 : CertTree := (.branch false t51631 [(2,t51632),(3,t51633),(5,t51634),(7,t51635)])
theorem t26475_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,3,0,2,7] [] [] t26475 = true := by
  dsimp only [t26475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51631_ok,t51632_ok,t51633_ok,t51634_ok,t51635_ok]
  decide +kernel
def t26474 : CertTree := (.dual 10000 [(3333,p 0xa94a48a52078c628b1c318818c2),(3334,p 0x2108)] [])
theorem t26474_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,3,7,2,0] [] [] t26474 = true := by
  decide +kernel
def t26473 : CertTree := (.branch false t51626 [(2,t51627),(3,t51628),(7,t51629),(9,t51630)])
theorem t26473_ok : checkTreeNode 11 72 8 [1,4,0,0,6,7,3,0,2,0] [] [] t26473 = true := by
  dsimp only [t26473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51626_ok,t51627_ok,t51628_ok,t51629_ok,t51630_ok]
  decide +kernel
def t26472 : CertTree := (.branch false t51621 [(2,t51622),(5,t51623),(7,t51624),(9,t51625)])
theorem t26472_ok : checkTreeNode 11 72 8 [1,4,0,7,6,0,3,0,2,0] [] [] t26472 = true := by
  dsimp only [t26472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51621_ok,t51622_ok,t51623_ok,t51624_ok,t51625_ok]
  decide +kernel
def t26471 : CertTree := (.branch false t51616 [(3,t51617),(5,t51618),(7,t51619),(9,t51620)])
theorem t26471_ok : checkTreeNode 11 72 8 [1,4,7,0,6,0,3,0,2,0] [] [] t26471 = true := by
  dsimp only [t26471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51616_ok,t51617_ok,t51618_ok,t51619_ok,t51620_ok]
  decide +kernel
def t26470 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t26470_ok : checkTreeNode 11 72 8 [1,4,0,0,6,0,3,0,2,0] [7] [] t26470 = true := by
  decide +kernel
def t26469 : CertTree := (.branch false t51611 [(2,t51612),(4,t51613),(5,t51614),(7,t51615)])
theorem t26469_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,3,0,2,7] [] [] t26469 = true := by
  dsimp only [t26469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51611_ok,t51612_ok,t51613_ok,t51614_ok,t51615_ok]
  decide +kernel
def t26468 : CertTree := (.dual 9 [(1,p 0x15294914a40a51c99e31482c418820c2),(1,p 0x15294914a40d2c529020c6),(1,p 0x1529491a294a)] [])
theorem t26468_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,3,7,2,0] [] [] t26468 = true := by
  decide +kernel
def t26467 : CertTree := (.branch false t51606 [(2,t51607),(4,t51608),(7,t51609),(9,t51610)])
theorem t26467_ok : checkTreeNode 11 72 8 [1,4,0,6,0,7,3,0,2,0] [] [] t26467 = true := by
  dsimp only [t26467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51606_ok,t51607_ok,t51608_ok,t51609_ok,t51610_ok]
  decide +kernel
def t26466 : CertTree := (.branch false t51601 [(2,t51602),(5,t51603),(7,t51604),(9,t51605)])
theorem t26466_ok : checkTreeNode 11 72 8 [1,4,0,6,7,0,3,0,2,0] [] [] t26466 = true := by
  dsimp only [t26466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51601_ok,t51602_ok,t51603_ok,t51604_ok,t51605_ok]
  decide +kernel
def t26465 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t26465_ok : checkTreeNode 11 72 8 [1,4,7,6,0,0,3,0,2,0] [] [] t26465 = true := by
  decide +kernel
def t26464 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t26464_ok : checkTreeNode 11 72 8 [1,4,0,6,0,0,3,0,2,0] [7] [] t26464 = true := by
  decide +kernel
def t26463 : CertTree := (.branch false t51596 [(3,t51597),(4,t51598),(5,t51599),(7,t51600)])
theorem t26463_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,3,0,2,7] [] [] t26463 = true := by
  dsimp only [t26463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51596_ok,t51597_ok,t51598_ok,t51599_ok,t51600_ok]
  decide +kernel
def t26462 : CertTree := (.conflictDup 1 3 6 8)
theorem t26462_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,3,7,2,0] [] [] t26462 = true := by
  decide +kernel
def t26461 : CertTree := (.conflictDup 1 3 5 7)
theorem t26461_ok : checkTreeNode 11 72 8 [1,4,6,0,0,7,3,0,2,0] [] [] t26461 = true := by
  decide +kernel
def t26460 : CertTree := (.branch false t51591 [(3,t51592),(5,t51593),(7,t51594),(9,t51595)])
theorem t26460_ok : checkTreeNode 11 72 8 [1,4,6,0,7,0,3,0,2,0] [] [] t26460 = true := by
  dsimp only [t26460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51591_ok,t51592_ok,t51593_ok,t51594_ok,t51595_ok]
  decide +kernel
def t26459 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t26459_ok : checkTreeNode 11 72 8 [1,4,6,7,0,0,3,0,2,0] [] [] t26459 = true := by
  decide +kernel
def t26458 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa278c41852082902),(2,p 0x2a529254a41c89e68a41842082102),(2,p 0xa94a48a42079a2908),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t26458_ok : checkTreeNode 11 72 8 [1,4,6,0,0,0,3,0,2,0] [7] [] t26458 = true := by
  decide +kernel
def t10898 : CertTree := (.dual 3 [(1,p 0x15294914a40f34b1c318818c2)] [])
theorem t10898_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,3,6,2,0] [] [] t10898 = true := by
  decide +kernel
def t10897 : CertTree := (.branch false t26476 [(2,t26477),(3,t26478),(4,t26479),(7,t26480),(9,t26481)])
theorem t10897_ok : checkTreeNode 11 72 7 [1,4,0,0,0,6,3,0,2,0] [] [] t10897 = true := by
  dsimp only [t10897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26476_ok,t26477_ok,t26478_ok,t26479_ok,t26480_ok,t26481_ok]
  decide +kernel
def t10896 : CertTree := (.branch false t26470 [(2,t26471),(3,t26472),(5,t26473),(7,t26474),(9,t26475)])
theorem t10896_ok : checkTreeNode 11 72 7 [1,4,0,0,6,0,3,0,2,0] [] [] t10896 = true := by
  dsimp only [t10896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26470_ok,t26471_ok,t26472_ok,t26473_ok,t26474_ok,t26475_ok]
  decide +kernel
def t10895 : CertTree := (.branch false t26464 [(2,t26465),(4,t26466),(5,t26467),(7,t26468),(9,t26469)])
theorem t10895_ok : checkTreeNode 11 72 7 [1,4,0,6,0,0,3,0,2,0] [] [] t10895 = true := by
  dsimp only [t10895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26464_ok,t26465_ok,t26466_ok,t26467_ok,t26468_ok,t26469_ok]
  decide +kernel
def t10894 : CertTree := (.branch false t26458 [(3,t26459),(4,t26460),(5,t26461),(7,t26462),(9,t26463)])
theorem t10894_ok : checkTreeNode 11 72 7 [1,4,6,0,0,0,3,0,2,0] [] [] t10894 = true := by
  dsimp only [t10894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26458_ok,t26459_ok,t26460_ok,t26461_ok,t26462_ok,t26463_ok]
  decide +kernel
end Pure11L72
