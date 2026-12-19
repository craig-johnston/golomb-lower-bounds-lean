import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230486 : CertTree := (.conflictDup 2 4 7 9)
theorem t230486_ok : checkTreeNode 11 72 19 [6,1,9,12,2,11,4,18,3,5] [] [] t230486 = true := by
  decide +kernel
def t230485 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230485_ok : checkTreeNode 11 72 19 [6,1,9,12,2,11,4,0,3,5] [18] [] t230485 = true := by
  decide +kernel
def t230165 : CertTree := (.branch false t230485 [(7,t230486)])
theorem t230165_ok : checkTreeNode 11 72 18 [6,1,9,12,2,11,4,0,3,5] [] [] t230165 = true := by
  dsimp only [t230165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230485_ok,t230486_ok]
  decide +kernel
def t229450 : CertTree := (.advance 4 7 t230165)
theorem t229450_ok : checkTreeNode 11 72 17 [6,1,9,12,2,11,4,0,3,5] [] [] t229450 = true := by
  dsimp only [t229450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230165_ok]
  decide +kernel
def t227582 : CertTree := (.advance 0 3 t229450)
theorem t227582_ok : checkTreeNode 11 72 16 [6,1,9,12,2,11,4,0,3,5] [] [] t227582 = true := by
  dsimp only [t227582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229450_ok]
  decide +kernel
def t224109 : CertTree := (.conflictDup 3 6 6 9)
theorem t224109_ok : checkTreeNode 11 72 15 [6,1,0,10,2,9,4,14,3,5] [] [] t224109 = true := by
  decide +kernel
def t224108 : CertTree := (.conflictDup 1 3 4 7)
theorem t224108_ok : checkTreeNode 11 72 15 [6,1,14,10,2,9,4,0,3,5] [] [] t224108 = true := by
  decide +kernel
def t224107 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224107_ok : checkTreeNode 11 72 15 [6,1,0,10,2,9,4,0,3,5] [14] [] t224107 = true := by
  decide +kernel
def t224106 : CertTree := (.advance 5 7 t227582)
theorem t224106_ok : checkTreeNode 11 72 15 [6,1,9,12,2,11,4,0,3,5] [] [] t224106 = true := by
  dsimp only [t224106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227582_ok]
  decide +kernel
def t215875 : CertTree := (.branch false t224107 [(2,t224108),(7,t224109)])
theorem t215875_ok : checkTreeNode 11 72 14 [6,1,0,10,2,9,4,0,3,5] [] [] t215875 = true := by
  dsimp only [t215875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224107_ok,t224108_ok,t224109_ok]
  decide +kernel
def t215874 : CertTree := (.conflictDup 3 6 7 10)
theorem t215874_ok : checkTreeNode 11 72 14 [6,1,0,9,2,10,4,13,3,5] [] [] t215874 = true := by
  decide +kernel
def t215873 : CertTree := (.conflictDup 1 3 5 7)
theorem t215873_ok : checkTreeNode 11 72 14 [6,1,13,9,2,10,4,0,3,5] [] [] t215873 = true := by
  decide +kernel
def t215872 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215872_ok : checkTreeNode 11 72 14 [6,1,0,9,2,10,4,0,3,5] [13] [] t215872 = true := by
  decide +kernel
def t215871 : CertTree := (.advance 3 5 t224106)
theorem t215871_ok : checkTreeNode 11 72 14 [6,1,9,12,2,11,4,0,3,5] [] [] t215871 = true := by
  dsimp only [t215871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224106_ok]
  decide +kernel
def t215870 : CertTree := (.conflictDup 4 6 6 8)
theorem t215870_ok : checkTreeNode 11 72 14 [4,1,0,10,2,13,7,8,3,6] [] [] t215870 = true := by
  decide +kernel
def t215869 : CertTree := (.conflictDup 1 4 6 10)
theorem t215869_ok : checkTreeNode 11 72 14 [4,1,13,10,2,0,7,8,3,6] [] [] t215869 = true := by
  decide +kernel
def t215868 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215868_ok : checkTreeNode 11 72 14 [4,1,0,10,2,0,7,8,3,6] [13] [] t215868 = true := by
  decide +kernel
def t199261 : CertTree := (.advance 5 7 t215875)
theorem t199261_ok : checkTreeNode 11 72 13 [6,1,0,10,2,9,4,0,3,5] [] [] t199261 = true := by
  dsimp only [t199261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215875_ok]
  decide +kernel
def t199260 : CertTree := (.conflictDup 4 7 7 10)
theorem t199260_ok : checkTreeNode 11 72 13 [6,1,0,9,2,12,4,10,3,5] [] [] t199260 = true := by
  decide +kernel
def t199259 : CertTree := (.conflictDup 1 3 7 9)
theorem t199259_ok : checkTreeNode 11 72 13 [6,1,12,9,2,0,4,10,3,5] [] [] t199259 = true := by
  decide +kernel
def t199258 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199258_ok : checkTreeNode 11 72 13 [6,1,0,9,2,0,4,10,3,5] [12] [] t199258 = true := by
  decide +kernel
def t199257 : CertTree := (.branch false t215872 [(2,t215873),(7,t215874)])
theorem t199257_ok : checkTreeNode 11 72 13 [6,1,0,9,2,10,4,0,3,5] [] [] t199257 = true := by
  dsimp only [t199257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215872_ok,t215873_ok,t215874_ok]
  decide +kernel
def t199256 : CertTree := (.conflictDup 5 7 7 9)
theorem t199256_ok : checkTreeNode 11 72 13 [6,1,9,0,2,11,4,12,3,5] [] [] t199256 = true := by
  decide +kernel
def t199255 : CertTree := (.advance 4 6 t215871)
theorem t199255_ok : checkTreeNode 11 72 13 [6,1,9,12,2,11,4,0,3,5] [] [] t199255 = true := by
  dsimp only [t199255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215871_ok]
  decide +kernel
def t199254 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t199254_ok : checkTreeNode 11 72 13 [6,1,9,0,2,11,4,0,3,5] [12] [] t199254 = true := by
  decide +kernel
def t199253 : CertTree := (.conflictDup 5 7 7 9)
theorem t199253_ok : checkTreeNode 11 72 13 [5,1,8,0,2,11,4,12,3,7] [] [] t199253 = true := by
  decide +kernel
def t199252 : CertTree := (.conflictDup 0 3 3 5)
theorem t199252_ok : checkTreeNode 11 72 13 [5,1,8,12,2,11,4,0,3,7] [] [] t199252 = true := by
  decide +kernel
def t199251 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t199251_ok : checkTreeNode 11 72 13 [5,1,8,0,2,11,4,0,3,7] [12] [] t199251 = true := by
  decide +kernel
def t199250 : CertTree := (.branch false t215868 [(2,t215869),(5,t215870)])
theorem t199250_ok : checkTreeNode 11 72 13 [4,1,0,10,2,0,7,8,3,6] [] [] t199250 = true := by
  dsimp only [t199250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215868_ok,t215869_ok,t215870_ok]
  decide +kernel
def t199249 : CertTree := (.conflictDup 3 5 7 9)
theorem t199249_ok : checkTreeNode 11 72 13 [4,1,0,12,2,8,7,11,3,6] [] [] t199249 = true := by
  decide +kernel
def t199248 : CertTree := (.conflictDup 0 3 4 7)
theorem t199248_ok : checkTreeNode 11 72 13 [4,1,12,0,2,8,7,11,3,6] [] [] t199248 = true := by
  decide +kernel
def t199247 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199247_ok : checkTreeNode 11 72 13 [4,1,0,0,2,8,7,11,3,6] [12] [] t199247 = true := by
  decide +kernel
def t199246 : CertTree := (.conflictDup 3 6 7 10)
theorem t199246_ok : checkTreeNode 11 72 13 [4,1,0,11,2,8,7,12,3,6] [] [] t199246 = true := by
  decide +kernel
def t199245 : CertTree := (.conflictDup 0 3 4 7)
theorem t199245_ok : checkTreeNode 11 72 13 [4,1,12,11,2,8,7,0,3,6] [] [] t199245 = true := by
  decide +kernel
def t199244 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199244_ok : checkTreeNode 11 72 13 [4,1,0,11,2,8,7,0,3,6] [12] [] t199244 = true := by
  decide +kernel
def t199243 : CertTree := (.conflictDup 4 6 7 9)
theorem t199243_ok : checkTreeNode 11 72 13 [4,1,0,8,2,12,7,11,3,6] [] [] t199243 = true := by
  decide +kernel
def t199242 : CertTree := (.conflictDup 2 4 7 10)
theorem t199242_ok : checkTreeNode 11 72 13 [4,1,12,8,2,0,7,11,3,6] [] [] t199242 = true := by
  decide +kernel
def t199241 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199241_ok : checkTreeNode 11 72 13 [4,1,0,8,2,0,7,11,3,6] [12] [] t199241 = true := by
  decide +kernel
def t199240 : CertTree := (.conflictDup 3 6 7 10)
theorem t199240_ok : checkTreeNode 11 72 13 [4,1,0,8,2,11,7,12,3,6] [] [] t199240 = true := by
  decide +kernel
def t199239 : CertTree := (.conflictDup 2 4 4 7)
theorem t199239_ok : checkTreeNode 11 72 13 [4,1,12,8,2,11,7,0,3,6] [] [] t199239 = true := by
  decide +kernel
def t199238 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199238_ok : checkTreeNode 11 72 13 [4,1,0,8,2,11,7,0,3,6] [12] [] t199238 = true := by
  decide +kernel
def t199237 : CertTree := (.conflictDup 4 6 7 9)
theorem t199237_ok : checkTreeNode 11 72 13 [4,1,8,0,2,12,6,11,3,7] [] [] t199237 = true := by
  decide +kernel
def t199236 : CertTree := (.conflictDup 1 4 7 10)
theorem t199236_ok : checkTreeNode 11 72 13 [4,1,8,12,2,0,6,11,3,7] [] [] t199236 = true := by
  decide +kernel
def t199235 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199235_ok : checkTreeNode 11 72 13 [4,1,8,0,2,0,6,11,3,7] [12] [] t199235 = true := by
  decide +kernel
def t199234 : CertTree := (.conflictDup 3 5 7 9)
theorem t199234_ok : checkTreeNode 11 72 13 [4,1,0,12,2,6,9,11,3,7] [] [] t199234 = true := by
  decide +kernel
def t199233 : CertTree := (.conflictDup 0 3 4 7)
theorem t199233_ok : checkTreeNode 11 72 13 [4,1,12,0,2,6,9,11,3,7] [] [] t199233 = true := by
  decide +kernel
def t199232 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199232_ok : checkTreeNode 11 72 13 [4,1,0,0,2,6,9,11,3,7] [12] [] t199232 = true := by
  decide +kernel
def t199231 : CertTree := (.conflictDup 5 7 7 9)
theorem t199231_ok : checkTreeNode 11 72 13 [4,1,0,11,2,6,9,12,3,7] [] [] t199231 = true := by
  decide +kernel
def t199230 : CertTree := (.conflictDup 0 3 4 7)
theorem t199230_ok : checkTreeNode 11 72 13 [4,1,12,11,2,6,9,0,3,7] [] [] t199230 = true := by
  decide +kernel
def t199229 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199229_ok : checkTreeNode 11 72 13 [4,1,0,11,2,6,9,0,3,7] [12] [] t199229 = true := by
  decide +kernel
def t199228 : CertTree := (.conflictDup 5 7 7 10)
theorem t199228_ok : checkTreeNode 11 72 13 [4,1,0,6,2,12,9,11,3,7] [] [] t199228 = true := by
  decide +kernel
def t199227 : CertTree := (.conflictDup 1 5 7 10)
theorem t199227_ok : checkTreeNode 11 72 13 [4,1,12,6,2,0,9,11,3,7] [] [] t199227 = true := by
  decide +kernel
def t199226 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199226_ok : checkTreeNode 11 72 13 [4,1,0,6,2,0,9,11,3,7] [12] [] t199226 = true := by
  decide +kernel
def t199225 : CertTree := (.conflictDup 4 7 7 10)
theorem t199225_ok : checkTreeNode 11 72 13 [4,1,0,6,2,11,9,12,3,7] [] [] t199225 = true := by
  decide +kernel
def t199224 : CertTree := (.conflictDup 2 5 5 7)
theorem t199224_ok : checkTreeNode 11 72 13 [4,1,12,6,2,11,9,0,3,7] [] [] t199224 = true := by
  decide +kernel
def t199223 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199223_ok : checkTreeNode 11 72 13 [4,1,0,6,2,11,9,0,3,7] [12] [] t199223 = true := by
  decide +kernel
def t171991 : CertTree := (.advance 3 5 t199261)
theorem t171991_ok : checkTreeNode 11 72 12 [6,1,0,10,2,9,4,0,3,5] [] [] t171991 = true := by
  dsimp only [t171991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199261_ok]
  decide +kernel
def t171990 : CertTree := (.branch false t199258 [(2,t199259),(5,t199260)])
theorem t171990_ok : checkTreeNode 11 72 12 [6,1,0,9,2,0,4,10,3,5] [] [] t171990 = true := by
  dsimp only [t171990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199258_ok,t199259_ok,t199260_ok]
  decide +kernel
def t171989 : CertTree := (.advance 4 6 t199257)
theorem t171989_ok : checkTreeNode 11 72 12 [6,1,0,9,2,10,4,0,3,5] [] [] t171989 = true := by
  dsimp only [t171989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199257_ok]
  decide +kernel
def t171988 : CertTree := (.dual 10 [(1,p 0x1e398a2c520c2904),(2,p 0x3c63142908)] [])
theorem t171988_ok : checkTreeNode 11 72 12 [6,1,9,0,2,0,4,11,3,5] [] [] t171988 = true := by
  decide +kernel
def t171987 : CertTree := (.branch false t199254 [(3,t199255),(7,t199256)])
theorem t171987_ok : checkTreeNode 11 72 12 [6,1,9,0,2,11,4,0,3,5] [] [] t171987 = true := by
  dsimp only [t171987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199254_ok,t199255_ok,t199256_ok]
  decide +kernel
def t171986 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t171986_ok : checkTreeNode 11 72 12 [6,1,9,11,2,0,4,0,3,5] [] [] t171986 = true := by
  decide +kernel
def t171985 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t171985_ok : checkTreeNode 11 72 12 [6,1,9,0,2,0,4,0,3,5] [11] [] t171985 = true := by
  decide +kernel
def t171984 : CertTree := (.conflictDup 0 3 7 9)
theorem t171984_ok : checkTreeNode 11 72 12 [5,1,8,0,2,0,4,11,3,7] [] [] t171984 = true := by
  decide +kernel
def t171983 : CertTree := (.branch false t199251 [(3,t199252),(7,t199253)])
theorem t171983_ok : checkTreeNode 11 72 12 [5,1,8,0,2,11,4,0,3,7] [] [] t171983 = true := by
  dsimp only [t171983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199251_ok,t199252_ok,t199253_ok]
  decide +kernel
def t171982 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t171982_ok : checkTreeNode 11 72 12 [5,1,8,11,2,0,4,0,3,7] [] [] t171982 = true := by
  decide +kernel
def t171981 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t171981_ok : checkTreeNode 11 72 12 [5,1,8,0,2,0,4,0,3,7] [11] [] t171981 = true := by
  decide +kernel
def t171980 : CertTree := (.advance 3 5 t199250)
theorem t171980_ok : checkTreeNode 11 72 12 [4,1,0,10,2,0,7,8,3,6] [] [] t171980 = true := by
  dsimp only [t171980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199250_ok]
  decide +kernel
def t171979 : CertTree := (.branch false t199247 [(2,t199248),(3,t199249)])
theorem t171979_ok : checkTreeNode 11 72 12 [4,1,0,0,2,8,7,11,3,6] [] [] t171979 = true := by
  dsimp only [t171979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199247_ok,t199248_ok,t199249_ok]
  decide +kernel
def t171978 : CertTree := (.branch false t199244 [(2,t199245),(7,t199246)])
theorem t171978_ok : checkTreeNode 11 72 12 [4,1,0,11,2,8,7,0,3,6] [] [] t171978 = true := by
  dsimp only [t171978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199244_ok,t199245_ok,t199246_ok]
  decide +kernel
def t171977 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t171977_ok : checkTreeNode 11 72 12 [4,1,11,0,2,8,7,0,3,6] [] [] t171977 = true := by
  decide +kernel
def t171976 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t171976_ok : checkTreeNode 11 72 12 [4,1,0,0,2,8,7,0,3,6] [11] [] t171976 = true := by
  decide +kernel
def t171975 : CertTree := (.branch false t199241 [(2,t199242),(5,t199243)])
theorem t171975_ok : checkTreeNode 11 72 12 [4,1,0,8,2,0,7,11,3,6] [] [] t171975 = true := by
  dsimp only [t171975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199241_ok,t199242_ok,t199243_ok]
  decide +kernel
def t171974 : CertTree := (.branch false t199238 [(2,t199239),(7,t199240)])
theorem t171974_ok : checkTreeNode 11 72 12 [4,1,0,8,2,11,7,0,3,6] [] [] t171974 = true := by
  dsimp only [t171974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199238_ok,t199239_ok,t199240_ok]
  decide +kernel
def t171973 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t171973_ok : checkTreeNode 11 72 12 [4,1,11,8,2,0,7,0,3,6] [] [] t171973 = true := by
  decide +kernel
def t171972 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t171972_ok : checkTreeNode 11 72 12 [4,1,0,8,2,0,7,0,3,6] [11] [] t171972 = true := by
  decide +kernel
def t171971 : CertTree := (.branch false t199235 [(3,t199236),(5,t199237)])
theorem t171971_ok : checkTreeNode 11 72 12 [4,1,8,0,2,0,6,11,3,7] [] [] t171971 = true := by
  dsimp only [t171971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199235_ok,t199236_ok,t199237_ok]
  decide +kernel
def t171970 : CertTree := (.conflictDup 0 3 4 6)
theorem t171970_ok : checkTreeNode 11 72 12 [4,1,8,0,2,11,6,0,3,7] [] [] t171970 = true := by
  decide +kernel
def t171969 : CertTree := (.conflictDup 0 3 3 5)
theorem t171969_ok : checkTreeNode 11 72 12 [4,1,8,11,2,0,6,0,3,7] [] [] t171969 = true := by
  decide +kernel
def t171968 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t171968_ok : checkTreeNode 11 72 12 [4,1,8,0,2,0,6,0,3,7] [11] [] t171968 = true := by
  decide +kernel
def t171967 : CertTree := (.conflictDup 4 7 7 10)
theorem t171967_ok : checkTreeNode 11 72 12 [4,1,0,0,2,6,11,9,3,7] [] [] t171967 = true := by
  decide +kernel
def t171966 : CertTree := (.conflictDup 3 6 7 10)
theorem t171966_ok : checkTreeNode 11 72 12 [4,1,0,11,2,6,0,9,3,7] [] [] t171966 = true := by
  decide +kernel
def t171965 : CertTree := (.conflictDup 1 3 7 9)
theorem t171965_ok : checkTreeNode 11 72 12 [4,1,11,0,2,6,0,9,3,7] [] [] t171965 = true := by
  decide +kernel
def t171964 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t171964_ok : checkTreeNode 11 72 12 [4,1,0,0,2,6,0,9,3,7] [11] [] t171964 = true := by
  decide +kernel
def t171963 : CertTree := (.branch false t199232 [(2,t199233),(3,t199234)])
theorem t171963_ok : checkTreeNode 11 72 12 [4,1,0,0,2,6,9,11,3,7] [] [] t171963 = true := by
  dsimp only [t171963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199232_ok,t199233_ok,t199234_ok]
  decide +kernel
def t171962 : CertTree := (.branch false t199229 [(2,t199230),(7,t199231)])
theorem t171962_ok : checkTreeNode 11 72 12 [4,1,0,11,2,6,9,0,3,7] [] [] t171962 = true := by
  dsimp only [t171962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199229_ok,t199230_ok,t199231_ok]
  decide +kernel
def t171961 : CertTree := (.dual 5 [(1,p 0xa4202908),(1,p 0x94202908),(1,p 0x2108)] [])
theorem t171961_ok : checkTreeNode 11 72 12 [4,1,11,0,2,6,9,0,3,7] [] [] t171961 = true := by
  decide +kernel
def t171960 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t171960_ok : checkTreeNode 11 72 12 [4,1,0,0,2,6,9,0,3,7] [11] [] t171960 = true := by
  decide +kernel
def t171959 : CertTree := (.branch false t199226 [(2,t199227),(5,t199228)])
theorem t171959_ok : checkTreeNode 11 72 12 [4,1,0,6,2,0,9,11,3,7] [] [] t171959 = true := by
  dsimp only [t171959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199226_ok,t199227_ok,t199228_ok]
  decide +kernel
def t171958 : CertTree := (.branch false t199223 [(2,t199224),(7,t199225)])
theorem t171958_ok : checkTreeNode 11 72 12 [4,1,0,6,2,11,9,0,3,7] [] [] t171958 = true := by
  dsimp only [t171958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199223_ok,t199224_ok,t199225_ok]
  decide +kernel
def t171957 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t171957_ok : checkTreeNode 11 72 12 [4,1,11,6,2,0,9,0,3,7] [] [] t171957 = true := by
  decide +kernel
def t171956 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t171956_ok : checkTreeNode 11 72 12 [4,1,0,6,2,0,9,0,3,7] [11] [] t171956 = true := by
  decide +kernel
def t136702 : CertTree := (.conflictDup 4 6 7 9)
theorem t136702_ok : checkTreeNode 11 72 11 [6,1,0,0,2,10,4,9,3,5] [] [] t136702 = true := by
  decide +kernel
def t136701 : CertTree := (.conflictDup 3 5 7 9)
theorem t136701_ok : checkTreeNode 11 72 11 [6,1,0,10,2,0,4,9,3,5] [] [] t136701 = true := by
  decide +kernel
def t136700 : CertTree := (.conflictDup 0 3 7 10)
theorem t136700_ok : checkTreeNode 11 72 11 [6,1,10,0,2,0,4,9,3,5] [] [] t136700 = true := by
  decide +kernel
def t136699 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136699_ok : checkTreeNode 11 72 11 [6,1,0,0,2,0,4,9,3,5] [10] [] t136699 = true := by
  decide +kernel
def t136698 : CertTree := (.conflictDup 5 7 7 9)
theorem t136698_ok : checkTreeNode 11 72 11 [6,1,0,0,2,9,4,10,3,5] [] [] t136698 = true := by
  decide +kernel
def t136697 : CertTree := (.advance 4 6 t171991)
theorem t136697_ok : checkTreeNode 11 72 11 [6,1,0,10,2,9,4,0,3,5] [] [] t136697 = true := by
  dsimp only [t136697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171991_ok]
  decide +kernel
def t136696 : CertTree := (.conflictDup 1 3 4 6)
theorem t136696_ok : checkTreeNode 11 72 11 [6,1,10,0,2,9,4,0,3,5] [] [] t136696 = true := by
  decide +kernel
def t136695 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t136695_ok : checkTreeNode 11 72 11 [6,1,0,0,2,9,4,0,3,5] [10] [] t136695 = true := by
  decide +kernel
def t136694 : CertTree := (.advance 3 5 t171990)
theorem t136694_ok : checkTreeNode 11 72 11 [6,1,0,9,2,0,4,10,3,5] [] [] t136694 = true := by
  dsimp only [t136694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171990_ok]
  decide +kernel
def t136693 : CertTree := (.advance 3 5 t171989)
theorem t136693_ok : checkTreeNode 11 72 11 [6,1,0,9,2,10,4,0,3,5] [] [] t136693 = true := by
  dsimp only [t136693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171989_ok]
  decide +kernel
def t136692 : CertTree := (.conflictDup 1 3 3 5)
theorem t136692_ok : checkTreeNode 11 72 11 [6,1,10,9,2,0,4,0,3,5] [] [] t136692 = true := by
  decide +kernel
def t136691 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t136691_ok : checkTreeNode 11 72 11 [6,1,0,9,2,0,4,0,3,5] [10] [] t136691 = true := by
  decide +kernel
def t136690 : CertTree := (.branch false t171985 [(3,t171986),(5,t171987),(7,t171988)])
theorem t136690_ok : checkTreeNode 11 72 11 [6,1,9,0,2,0,4,0,3,5] [] [] t136690 = true := by
  dsimp only [t136690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171985_ok,t171986_ok,t171987_ok,t171988_ok]
  decide +kernel
def t136689 : CertTree := (.branch false t171981 [(3,t171982),(5,t171983),(7,t171984)])
theorem t136689_ok : checkTreeNode 11 72 11 [5,1,8,0,2,0,4,0,3,7] [] [] t136689 = true := by
  dsimp only [t136689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171981_ok,t171982_ok,t171983_ok,t171984_ok]
  decide +kernel
def t136688 : CertTree := (.conflictDup 5 7 7 10)
theorem t136688_ok : checkTreeNode 11 72 11 [4,1,0,0,2,10,7,8,3,6] [] [] t136688 = true := by
  decide +kernel
def t136687 : CertTree := (.advance 7 9 t171980)
theorem t136687_ok : checkTreeNode 11 72 11 [4,1,0,10,2,0,7,8,3,6] [] [] t136687 = true := by
  dsimp only [t136687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171980_ok]
  decide +kernel
def t136686 : CertTree := (.conflictDup 1 3 7 9)
theorem t136686_ok : checkTreeNode 11 72 11 [4,1,10,0,2,0,7,8,3,6] [] [] t136686 = true := by
  decide +kernel
def t136685 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t136685_ok : checkTreeNode 11 72 11 [4,1,0,0,2,0,7,8,3,6] [10] [] t136685 = true := by
  decide +kernel
def t136684 : CertTree := (.branch false t171976 [(2,t171977),(3,t171978),(7,t171979)])
theorem t136684_ok : checkTreeNode 11 72 11 [4,1,0,0,2,8,7,0,3,6] [] [] t136684 = true := by
  dsimp only [t136684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171976_ok,t171977_ok,t171978_ok,t171979_ok]
  decide +kernel
def t136683 : CertTree := (.branch false t171972 [(2,t171973),(5,t171974),(7,t171975)])
theorem t136683_ok : checkTreeNode 11 72 11 [4,1,0,8,2,0,7,0,3,6] [] [] t136683 = true := by
  dsimp only [t136683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171972_ok,t171973_ok,t171974_ok,t171975_ok]
  decide +kernel
def t136682 : CertTree := (.branch false t171968 [(3,t171969),(5,t171970),(7,t171971)])
theorem t136682_ok : checkTreeNode 11 72 11 [4,1,8,0,2,0,6,0,3,7] [] [] t136682 = true := by
  dsimp only [t136682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171968_ok,t171969_ok,t171970_ok,t171971_ok]
  decide +kernel
def t136681 : CertTree := (.branch false t171964 [(2,t171965),(3,t171966),(6,t171967)])
theorem t136681_ok : checkTreeNode 11 72 11 [4,1,0,0,2,6,0,9,3,7] [] [] t136681 = true := by
  dsimp only [t136681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171964_ok,t171965_ok,t171966_ok,t171967_ok]
  decide +kernel
def t136680 : CertTree := (.branch false t171960 [(2,t171961),(3,t171962),(7,t171963)])
theorem t136680_ok : checkTreeNode 11 72 11 [4,1,0,0,2,6,9,0,3,7] [] [] t136680 = true := by
  dsimp only [t136680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171960_ok,t171961_ok,t171962_ok,t171963_ok]
  decide +kernel
def t136679 : CertTree := (.branch false t171956 [(2,t171957),(5,t171958),(7,t171959)])
theorem t136679_ok : checkTreeNode 11 72 11 [4,1,0,6,2,0,9,0,3,7] [] [] t136679 = true := by
  dsimp only [t136679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171956_ok,t171957_ok,t171958_ok,t171959_ok]
  decide +kernel
def t97821 : CertTree := (.branch false t136699 [(2,t136700),(3,t136701),(5,t136702)])
theorem t97821_ok : checkTreeNode 11 72 10 [6,1,0,0,2,0,4,9,3,5] [] [] t97821 = true := by
  dsimp only [t97821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136699_ok,t136700_ok,t136701_ok,t136702_ok]
  decide +kernel
def t97820 : CertTree := (.branch false t136695 [(2,t136696),(3,t136697),(7,t136698)])
theorem t97820_ok : checkTreeNode 11 72 10 [6,1,0,0,2,9,4,0,3,5] [] [] t97820 = true := by
  dsimp only [t97820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136695_ok,t136696_ok,t136697_ok,t136698_ok]
  decide +kernel
def t97819 : CertTree := (.branch false t136691 [(2,t136692),(5,t136693),(7,t136694)])
theorem t97819_ok : checkTreeNode 11 72 10 [6,1,0,9,2,0,4,0,3,5] [] [] t97819 = true := by
  dsimp only [t97819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136691_ok,t136692_ok,t136693_ok,t136694_ok]
  decide +kernel
def t97818 : CertTree := (.advance 1 3 t136690)
theorem t97818_ok : checkTreeNode 11 72 10 [6,1,9,0,2,0,4,0,3,5] [] [] t97818 = true := by
  dsimp only [t97818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136690_ok]
  decide +kernel
def t97817 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97817_ok : checkTreeNode 11 72 10 [6,1,0,0,2,0,4,0,3,5] [9] [] t97817 = true := by
  decide +kernel
def t97816 : CertTree := (.advance 8 10 t136689)
theorem t97816_ok : checkTreeNode 11 72 10 [5,1,8,0,2,0,4,0,3,7] [] [] t97816 = true := by
  dsimp only [t97816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136689_ok]
  decide +kernel
def t97815 : CertTree := (.branch false t136685 [(2,t136686),(3,t136687),(5,t136688)])
theorem t97815_ok : checkTreeNode 11 72 10 [4,1,0,0,2,0,7,8,3,6] [] [] t97815 = true := by
  dsimp only [t97815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136685_ok,t136686_ok,t136687_ok,t136688_ok]
  decide +kernel
def t97814 : CertTree := (.advance 4 6 t136684)
theorem t97814_ok : checkTreeNode 11 72 10 [4,1,0,0,2,8,7,0,3,6] [] [] t97814 = true := by
  dsimp only [t97814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136684_ok]
  decide +kernel
def t97813 : CertTree := (.advance 3 5 t136683)
theorem t97813_ok : checkTreeNode 11 72 10 [4,1,0,8,2,0,7,0,3,6] [] [] t97813 = true := by
  dsimp only [t97813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136683_ok]
  decide +kernel
def t97812 : CertTree := (.conflictDup 4 6 7 9)
theorem t97812_ok : checkTreeNode 11 72 10 [4,1,0,0,2,9,6,8,3,7] [] [] t97812 = true := by
  decide +kernel
def t97811 : CertTree := (.conflictDup 3 5 7 9)
theorem t97811_ok : checkTreeNode 11 72 10 [4,1,0,9,2,0,6,8,3,7] [] [] t97811 = true := by
  decide +kernel
def t97810 : CertTree := (.conflictDup 1 3 8 10)
theorem t97810_ok : checkTreeNode 11 72 10 [4,1,9,0,2,0,6,8,3,7] [] [] t97810 = true := by
  decide +kernel
def t97809 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97809_ok : checkTreeNode 11 72 10 [4,1,0,0,2,0,6,8,3,7] [9] [] t97809 = true := by
  decide +kernel
def t97808 : CertTree := (.advance 8 10 t136682)
theorem t97808_ok : checkTreeNode 11 72 10 [4,1,8,0,2,0,6,0,3,7] [] [] t97808 = true := by
  dsimp only [t97808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136682_ok]
  decide +kernel
def t97807 : CertTree := (.advance 8 10 t136681)
theorem t97807_ok : checkTreeNode 11 72 10 [4,1,0,0,2,6,0,9,3,7] [] [] t97807 = true := by
  dsimp only [t97807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136681_ok]
  decide +kernel
def t97806 : CertTree := (.advance 8 10 t136680)
theorem t97806_ok : checkTreeNode 11 72 10 [4,1,0,0,2,6,9,0,3,7] [] [] t97806 = true := by
  dsimp only [t97806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136680_ok]
  decide +kernel
def t97805 : CertTree := (.dual 9998 [(714,p 0x2aa92730939439c834618830c2),(715,p 0x131ce70e18c4),(1428,p 0x2239ce)] [])
theorem t97805_ok : checkTreeNode 11 72 10 [4,1,0,9,2,6,0,0,3,7] [] [] t97805 = true := by
  decide +kernel
def t97804 : CertTree := (.conflictDup 1 3 8 10)
theorem t97804_ok : checkTreeNode 11 72 10 [4,1,9,0,2,6,0,0,3,7] [] [] t97804 = true := by
  decide +kernel
def t97803 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97803_ok : checkTreeNode 11 72 10 [4,1,0,0,2,6,0,0,3,7] [9] [] t97803 = true := by
  decide +kernel
def t97802 : CertTree := (.dual 10000 [(1111,p 0x133c731431882c518828c2),(4445,p 0x1e318c)] [])
theorem t97802_ok : checkTreeNode 11 72 10 [4,1,0,6,2,0,0,9,3,7] [] [] t97802 = true := by
  decide +kernel
def t97801 : CertTree := (.advance 8 10 t136679)
theorem t97801_ok : checkTreeNode 11 72 10 [4,1,0,6,2,0,9,0,3,7] [] [] t97801 = true := by
  dsimp only [t97801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136679_ok]
  decide +kernel
def t97800 : CertTree := (.dual 9 [(1,p 0x2a98e730739439c82c518828c2),(3,p 0x2239ce)] [])
theorem t97800_ok : checkTreeNode 11 72 10 [4,1,0,6,2,9,0,0,3,7] [] [] t97800 = true := by
  decide +kernel
def t97799 : CertTree := (.conflictDup 1 3 8 10)
theorem t97799_ok : checkTreeNode 11 72 10 [4,1,9,6,2,0,0,0,3,7] [] [] t97799 = true := by
  decide +kernel
def t97798 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97798_ok : checkTreeNode 11 72 10 [4,1,0,6,2,0,0,0,3,7] [9] [] t97798 = true := by
  decide +kernel
def t60015 : CertTree := (.branch false t97817 [(2,t97818),(3,t97819),(5,t97820),(7,t97821)])
theorem t60015_ok : checkTreeNode 11 72 9 [6,1,0,0,2,0,4,0,3,5] [] [] t60015 = true := by
  dsimp only [t60015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97817_ok,t97818_ok,t97819_ok,t97820_ok,t97821_ok]
  decide +kernel
def t60014 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t60014_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,4,8,3,7] [] [] t60014 = true := by
  decide +kernel
def t60013 : CertTree := (.conflictDup 4 6 8 10)
theorem t60013_ok : checkTreeNode 11 72 9 [5,1,0,0,2,8,4,0,3,7] [] [] t60013 = true := by
  decide +kernel
def t60012 : CertTree := (.conflictDup 3 5 8 10)
theorem t60012_ok : checkTreeNode 11 72 9 [5,1,0,8,2,0,4,0,3,7] [] [] t60012 = true := by
  decide +kernel
def t60011 : CertTree := (.advance 1 3 t97816)
theorem t60011_ok : checkTreeNode 11 72 9 [5,1,8,0,2,0,4,0,3,7] [] [] t60011 = true := by
  dsimp only [t60011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97816_ok]
  decide +kernel
def t60010 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60010_ok : checkTreeNode 11 72 9 [5,1,0,0,2,0,4,0,3,7] [8] [] t60010 = true := by
  decide +kernel
def t60009 : CertTree := (.dual 2 [(1,p 0x34631458e18c4)] [])
theorem t60009_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,8,7,3,6] [] [] t60009 = true := by
  decide +kernel
def t60008 : CertTree := (.conflictDup 4 6 7 9)
theorem t60008_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,0,7,3,6] [] [] t60008 = true := by
  decide +kernel
def t60007 : CertTree := (.conflictDup 3 5 7 9)
theorem t60007_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,0,7,3,6] [] [] t60007 = true := by
  decide +kernel
def t60006 : CertTree := (.conflictDup 1 3 8 10)
theorem t60006_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,0,7,3,6] [] [] t60006 = true := by
  decide +kernel
def t60005 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t60005_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,0,7,3,6] [8] [] t60005 = true := by
  decide +kernel
def t60004 : CertTree := (.advance 8 10 t97815)
theorem t60004_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,7,8,3,6] [] [] t60004 = true := by
  dsimp only [t60004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97815_ok]
  decide +kernel
def t60003 : CertTree := (.advance 8 10 t97814)
theorem t60003_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,7,0,3,6] [] [] t60003 = true := by
  dsimp only [t60003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97814_ok]
  decide +kernel
def t60002 : CertTree := (.advance 8 10 t97813)
theorem t60002_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,7,0,3,6] [] [] t60002 = true := by
  dsimp only [t60002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97813_ok]
  decide +kernel
def t60001 : CertTree := (.conflictDup 1 3 8 10)
theorem t60001_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,7,0,3,6] [] [] t60001 = true := by
  decide +kernel
def t60000 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60000_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,7,0,3,6] [8] [] t60000 = true := by
  decide +kernel
def t59999 : CertTree := (.branch false t97809 [(2,t97810),(3,t97811),(5,t97812)])
theorem t59999_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,6,8,3,7] [] [] t59999 = true := by
  dsimp only [t59999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97809_ok,t97810_ok,t97811_ok,t97812_ok]
  decide +kernel
def t59998 : CertTree := (.conflictDup 4 6 8 10)
theorem t59998_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,6,0,3,7] [] [] t59998 = true := by
  decide +kernel
def t59997 : CertTree := (.conflictDup 3 5 8 10)
theorem t59997_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,6,0,3,7] [] [] t59997 = true := by
  decide +kernel
def t59996 : CertTree := (.advance 1 3 t97808)
theorem t59996_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,6,0,3,7] [] [] t59996 = true := by
  dsimp only [t59996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97808_ok]
  decide +kernel
def t59995 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59995_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,6,0,3,7] [8] [] t59995 = true := by
  decide +kernel
def t59994 : CertTree := (.branch false t97803 [(2,t97804),(3,t97805),(6,t97806),(7,t97807)])
theorem t59994_ok : checkTreeNode 11 72 9 [4,1,0,0,2,6,0,0,3,7] [] [] t59994 = true := by
  dsimp only [t59994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97803_ok,t97804_ok,t97805_ok,t97806_ok,t97807_ok]
  decide +kernel
def t59993 : CertTree := (.branch false t97798 [(2,t97799),(5,t97800),(6,t97801),(7,t97802)])
theorem t59993_ok : checkTreeNode 11 72 9 [4,1,0,6,2,0,0,0,3,7] [] [] t59993 = true := by
  dsimp only [t59993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97798_ok,t97799_ok,t97800_ok,t97801_ok,t97802_ok]
  decide +kernel
def t30558 : CertTree := (.advance 8 10 t60015)
theorem t30558_ok : checkTreeNode 11 72 8 [6,1,0,0,2,0,4,0,3,5] [] [] t30558 = true := by
  dsimp only [t30558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60015_ok]
  decide +kernel
def t30557 : CertTree := (.branch false t60010 [(2,t60011),(3,t60012),(5,t60013),(7,t60014)])
theorem t30557_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,4,0,3,7] [] [] t30557 = true := by
  dsimp only [t30557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60010_ok,t60011_ok,t60012_ok,t60013_ok,t60014_ok]
  decide +kernel
def t30556 : CertTree := (.dual 9999 [(833,p 0x15294914a40a51c992628f2c518828c2),(834,p 0xa94a48a52068c628b1c318818c2)] [])
theorem t30556_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,4,7,3,0] [] [] t30556 = true := by
  decide +kernel
def t30555 : CertTree := (.dual 20 [(1,p 0x1529492a520e29061482913c718830c2),(1,p 0xa94a493210710830b1c318818c2),(1,p 0x54a524990838b1c318818c2)] [])
theorem t30555_ok : checkTreeNode 11 72 8 [5,1,0,0,2,7,4,0,3,0] [] [] t30555 = true := by
  decide +kernel
def t30554 : CertTree := (.dual 10000 [(889,p 0x1529492a520e4c931439882c518828c2),(222,p 0x1529492a4a0e3c731431882c518828c2)] [])
theorem t30554_ok : checkTreeNode 11 72 8 [5,1,0,7,2,0,4,0,3,0] [] [] t30554 = true := by
  decide +kernel
def t30553 : CertTree := (.dual 10000 [(909,p 0x1529492a520e44831468a41852082902),(909,p 0x15294926420e3c73142908),(4546,p 0x5294)] [])
theorem t30553_ok : checkTreeNode 11 72 8 [5,1,7,0,2,0,4,0,3,0] [] [] t30553 = true := by
  decide +kernel
def t30552 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t30552_ok : checkTreeNode 11 72 8 [5,1,0,0,2,0,4,0,3,0] [7] [] t30552 = true := by
  decide +kernel
def t30551 : CertTree := (.branch false t60005 [(2,t60006),(3,t60007),(5,t60008),(6,t60009)])
theorem t30551_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,0,7,3,6] [] [] t30551 = true := by
  dsimp only [t30551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60005_ok,t60006_ok,t60007_ok,t60008_ok,t60009_ok]
  decide +kernel
def t30550 : CertTree := (.branch false t60000 [(2,t60001),(3,t60002),(5,t60003),(7,t60004)])
theorem t30550_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,7,0,3,6] [] [] t30550 = true := by
  dsimp only [t30550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60000_ok,t60001_ok,t60002_ok,t60003_ok,t60004_ok]
  decide +kernel
def t30549 : CertTree := (.conflictDup 4 6 8 10)
theorem t30549_ok : checkTreeNode 11 72 8 [4,1,0,0,2,7,0,0,3,6] [] [] t30549 = true := by
  decide +kernel
def t30548 : CertTree := (.conflictDup 3 5 8 10)
theorem t30548_ok : checkTreeNode 11 72 8 [4,1,0,7,2,0,0,0,3,6] [] [] t30548 = true := by
  decide +kernel
def t30547 : CertTree := (.dual 4 [(1,p 0x54f3463142908),(1,p 0x44f3463142908),(2,p 0x39ce)] [])
theorem t30547_ok : checkTreeNode 11 72 8 [4,1,7,0,2,0,0,0,3,6] [] [] t30547 = true := by
  decide +kernel
def t30546 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t30546_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,0,0,3,6] [7] [] t30546 = true := by
  decide +kernel
def t30545 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t30545_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,0,6,3,7] [] [] t30545 = true := by
  decide +kernel
def t30544 : CertTree := (.dual 9999 [(833,p 0x15294914a40a51c992628f2c518828c2),(834,p 0xa94a48a52068c628b1c318818c2)] [])
theorem t30544_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,7,6,3,0] [] [] t30544 = true := by
  decide +kernel
def t30543 : CertTree := (.conflictDup 4 6 7 9)
theorem t30543_ok : checkTreeNode 11 72 8 [4,1,0,0,2,7,0,6,3,0] [] [] t30543 = true := by
  decide +kernel
def t30542 : CertTree := (.conflictDup 3 5 7 9)
theorem t30542_ok : checkTreeNode 11 72 8 [4,1,0,7,2,0,0,6,3,0] [] [] t30542 = true := by
  decide +kernel
def t30541 : CertTree := (.dual 16 [(1,p 0x15294914a4134c831468a41852082902),(1,p 0xa94a48f3463142108),(5,p 0x2a52923c63182108),(1,p 0x52943c63182108)] [])
theorem t30541_ok : checkTreeNode 11 72 8 [4,1,7,0,2,0,0,6,3,0] [] [] t30541 = true := by
  decide +kernel
def t30540 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t30540_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,0,6,3,0] [7] [] t30540 = true := by
  decide +kernel
def t30539 : CertTree := (.branch false t59995 [(2,t59996),(3,t59997),(5,t59998),(7,t59999)])
theorem t30539_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,6,0,3,7] [] [] t30539 = true := by
  dsimp only [t30539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59995_ok,t59996_ok,t59997_ok,t59998_ok,t59999_ok]
  decide +kernel
def t30538 : CertTree := (.dual 9999 [(833,p 0x15294914a40a51c992628f2c518828c2),(834,p 0xa94a48a52068c628b1c318818c2)] [])
theorem t30538_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,6,7,3,0] [] [] t30538 = true := by
  decide +kernel
def t30537 : CertTree := (.dual 20 [(1,p 0x1529492a520e29061482913c718830c2),(1,p 0xa94a493210710830b1c318818c2),(1,p 0x54a524990838b1c318818c2)] [])
theorem t30537_ok : checkTreeNode 11 72 8 [4,1,0,0,2,7,6,0,3,0] [] [] t30537 = true := by
  decide +kernel
def t30536 : CertTree := (.dual 10000 [(889,p 0x1529492a520e4c931439882c518828c2),(222,p 0x1529492a4a0e3c731431882c518828c2)] [])
theorem t30536_ok : checkTreeNode 11 72 8 [4,1,0,7,2,0,6,0,3,0] [] [] t30536 = true := by
  decide +kernel
def t30535 : CertTree := (.dual 10000 [(909,p 0x1529492a520e44831468a41852082902),(909,p 0x15294926420e3c73142908),(4546,p 0x5294)] [])
theorem t30535_ok : checkTreeNode 11 72 8 [4,1,7,0,2,0,6,0,3,0] [] [] t30535 = true := by
  decide +kernel
def t30534 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t30534_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,6,0,3,0] [7] [] t30534 = true := by
  decide +kernel
def t30533 : CertTree := (.advance 4 6 t59994)
theorem t30533_ok : checkTreeNode 11 72 8 [4,1,0,0,2,6,0,0,3,7] [] [] t30533 = true := by
  dsimp only [t30533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59994_ok]
  decide +kernel
def t30532 : CertTree := (.dual 10000 [(714,p 0x15294914a41524e612728f34618828c2),(476,p 0x15294914a4111ce60e728b1c318818c2),(239,p 0x1529490e738b1c318818c2),(5238,p 0x5294)] [])
theorem t30532_ok : checkTreeNode 11 72 8 [4,1,0,0,2,6,0,7,3,0] [] [] t30532 = true := by
  decide +kernel
def t30531 : CertTree := (.dual 20 [(1,p 0x1529492a520e29061482913c718830c2),(1,p 0xa94a493210710830b1c318818c2),(1,p 0x54a524990838b1c318818c2)] [])
theorem t30531_ok : checkTreeNode 11 72 8 [4,1,0,0,2,6,7,0,3,0] [] [] t30531 = true := by
  decide +kernel
def t30530 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30530_ok : checkTreeNode 11 72 8 [4,1,0,7,2,6,0,0,3,0] [] [] t30530 = true := by
  decide +kernel
def t30529 : CertTree := (.conflictDup 1 3 4 6)
theorem t30529_ok : checkTreeNode 11 72 8 [4,1,7,0,2,6,0,0,3,0] [] [] t30529 = true := by
  decide +kernel
def t30528 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t30528_ok : checkTreeNode 11 72 8 [4,1,0,0,2,6,0,0,3,0] [7] [] t30528 = true := by
  decide +kernel
def t30527 : CertTree := (.advance 3 5 t59993)
theorem t30527_ok : checkTreeNode 11 72 8 [4,1,0,6,2,0,0,0,3,7] [] [] t30527 = true := by
  dsimp only [t30527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59993_ok]
  decide +kernel
def t30526 : CertTree := (.dual 10000 [(449,p 0x15294914a4154c9314418834618828c2),(450,p 0x15294914a41544831439882c518828c2),(112,p 0x15294914a4133c731431882c518828c2),(6068,p 0x5294)] [])
theorem t30526_ok : checkTreeNode 11 72 8 [4,1,0,6,2,0,0,7,3,0] [] [] t30526 = true := by
  decide +kernel
def t30525 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c731439882c518820c2),(666,p 0x1529492a520e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t30525_ok : checkTreeNode 11 72 8 [4,1,0,6,2,0,7,0,3,0] [] [] t30525 = true := by
  decide +kernel
def t30524 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30524_ok : checkTreeNode 11 72 8 [4,1,0,6,2,7,0,0,3,0] [] [] t30524 = true := by
  decide +kernel
def t30523 : CertTree := (.conflictDup 1 3 3 5)
theorem t30523_ok : checkTreeNode 11 72 8 [4,1,7,6,2,0,0,0,3,0] [] [] t30523 = true := by
  decide +kernel
def t30522 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t30522_ok : checkTreeNode 11 72 8 [4,1,0,6,2,0,0,0,3,0] [7] [] t30522 = true := by
  decide +kernel
def t12657 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12657_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,4,6,3,5] [] [] t12657 = true := by
  decide +kernel
def t12656 : CertTree := (.conflictDup 4 6 8 10)
theorem t12656_ok : checkTreeNode 11 72 7 [0,1,0,0,2,6,4,0,3,5] [] [] t12656 = true := by
  decide +kernel
def t12655 : CertTree := (.conflictDup 3 5 8 10)
theorem t12655_ok : checkTreeNode 11 72 7 [0,1,0,6,2,0,4,0,3,5] [] [] t12655 = true := by
  decide +kernel
def t12654 : CertTree := (.dual 10004 [(278,p 0x54a41ca94628f1c830e410b),(833,p 0x54a41c78e628b14830a4107),(556,p 0x990838f1cc50a4207),(2222,p 0x5)] [])
theorem t12654_ok : checkTreeNode 11 72 7 [0,1,6,0,2,0,4,0,3,5] [] [] t12654 = true := by
  decide +kernel
def t12653 : CertTree := (.advance 0 2 t30558)
theorem t12653_ok : checkTreeNode 11 72 7 [6,1,0,0,2,0,4,0,3,5] [] [] t12653 = true := by
  dsimp only [t12653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30558_ok]
  decide +kernel
def t12652 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t12652_ok : checkTreeNode 11 72 7 [0,1,0,0,2,0,4,0,3,5] [6] [] t12652 = true := by
  decide +kernel
def t12651 : CertTree := (.branch false t30552 [(2,t30553),(3,t30554),(5,t30555),(7,t30556),(9,t30557)])
theorem t12651_ok : checkTreeNode 11 72 7 [5,1,0,0,2,0,4,0,3,0] [] [] t12651 = true := by
  dsimp only [t12651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30552_ok,t30553_ok,t30554_ok,t30555_ok,t30556_ok,t30557_ok]
  decide +kernel
def t12650 : CertTree := (.branch false t30546 [(2,t30547),(3,t30548),(5,t30549),(6,t30550),(7,t30551)])
theorem t12650_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,0,0,3,6] [] [] t12650 = true := by
  dsimp only [t12650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30546_ok,t30547_ok,t30548_ok,t30549_ok,t30550_ok,t30551_ok]
  decide +kernel
def t12649 : CertTree := (.branch false t30540 [(2,t30541),(3,t30542),(5,t30543),(6,t30544),(9,t30545)])
theorem t12649_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,0,6,3,0] [] [] t12649 = true := by
  dsimp only [t12649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30540_ok,t30541_ok,t30542_ok,t30543_ok,t30544_ok,t30545_ok]
  decide +kernel
def t12648 : CertTree := (.branch false t30534 [(2,t30535),(3,t30536),(5,t30537),(7,t30538),(9,t30539)])
theorem t12648_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,6,0,3,0] [] [] t12648 = true := by
  dsimp only [t12648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30534_ok,t30535_ok,t30536_ok,t30537_ok,t30538_ok,t30539_ok]
  decide +kernel
def t12647 : CertTree := (.branch false t30528 [(2,t30529),(3,t30530),(6,t30531),(7,t30532),(9,t30533)])
theorem t12647_ok : checkTreeNode 11 72 7 [4,1,0,0,2,6,0,0,3,0] [] [] t12647 = true := by
  dsimp only [t12647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30528_ok,t30529_ok,t30530_ok,t30531_ok,t30532_ok,t30533_ok]
  decide +kernel
def t12646 : CertTree := (.branch false t30522 [(2,t30523),(5,t30524),(6,t30525),(7,t30526),(9,t30527)])
theorem t12646_ok : checkTreeNode 11 72 7 [4,1,0,6,2,0,0,0,3,0] [] [] t12646 = true := by
  dsimp only [t12646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30522_ok,t30523_ok,t30524_ok,t30525_ok,t30526_ok,t30527_ok]
  decide +kernel
def t12645 : CertTree := (.dual 2 [(1,p 0x2a52924cf3463142908)] [])
theorem t12645_ok : checkTreeNode 11 72 7 [4,1,6,0,2,0,0,0,3,0] [] [] t12645 = true := by
  decide +kernel
def t12644 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t12644_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,0,0,3,0] [6] [] t12644 = true := by
  decide +kernel
def t3985 : CertTree := (.branch false t12652 [(0,t12653),(2,t12654),(3,t12655),(5,t12656),(7,t12657)])
theorem t3985_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,4,0,3,5] [] [] t3985 = true := by
  dsimp only [t3985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12652_ok,t12653_ok,t12654_ok,t12655_ok,t12656_ok,t12657_ok]
  decide +kernel
def t3984 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39520c51e68a310b),(2,p 0x2a5292294814a3911cc51a5883109),(2,p 0x15294914a40f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t3984_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,4,5,3,0] [] [] t3984 = true := by
  decide +kernel
def t3983 : CertTree := (.dual 2 [(1,p 0x2a52922508163863105)] [])
theorem t3983_ok : checkTreeNode 11 72 6 [0,1,0,0,2,5,4,0,3,0] [] [] t3983 = true := by
  decide +kernel
def t3982 : CertTree := (.dual 8 [(1,p 0x2a529254a41c98e628731058a3109),(2,p 0xa94a485)] [])
theorem t3982_ok : checkTreeNode 11 72 6 [0,1,0,5,2,0,4,0,3,0] [] [] t3982 = true := by
  decide +kernel
def t3981 : CertTree := (.dual 10000 [(769,p 0x2a529254a41c992628f18830a410b),(385,p 0x1529492a520e3c731458a4187),(5000,p 0x14a503)] [])
theorem t3981_ok : checkTreeNode 11 72 6 [0,1,5,0,2,0,4,0,3,0] [] [] t3981 = true := by
  decide +kernel
def t3980 : CertTree := (.advance 0 2 t12651)
theorem t3980_ok : checkTreeNode 11 72 6 [5,1,0,0,2,0,4,0,3,0] [] [] t3980 = true := by
  dsimp only [t3980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12651_ok]
  decide +kernel
def t3979 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e68a310b),(2,p 0x54a524a9483911cc51a5883109),(2,p 0x15294914840f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t3979_ok : checkTreeNode 11 72 6 [0,1,0,0,2,0,4,0,3,0] [5] [] t3979 = true := by
  decide +kernel
def t3978 : CertTree := (.branch false t12644 [(2,t12645),(3,t12646),(5,t12647),(6,t12648),(7,t12649),(9,t12650)])
theorem t3978_ok : checkTreeNode 11 72 6 [4,1,0,0,2,0,0,0,3,0] [] [] t3978 = true := by
  dsimp only [t3978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12644_ok,t12645_ok,t12646_ok,t12647_ok,t12648_ok,t12649_ok,t12650_ok]
  decide +kernel
def t920 : CertTree := (.dual 10004 [(302,p 0x54a524529055528c52268c310b),(34,p 0x54a524529055324c51a58a310b),(1812,p 0x54a52452904cd18c5163863107),(469,p 0x15294914a40d18c5163863105),(604,p 0x2a529218c60a4205)] [])
theorem t920_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,0,4,3,0] [] [] t920 = true := by
  decide +kernel
def t919 : CertTree := (.branch false t3979 [(0,t3980),(2,t3981),(3,t3982),(5,t3983),(7,t3984),(9,t3985)])
theorem t919_ok : checkTreeNode 11 72 5 [0,1,0,0,2,0,4,0,3,0] [] [] t919 = true := by
  dsimp only [t919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3979_ok,t3980_ok,t3981_ok,t3982_ok,t3983_ok,t3984_ok,t3985_ok]
  decide +kernel
def t918 : CertTree := (.dual 9999 [(571,p 0x54a524aaa51cc28e51e68c310d),(858,p 0x54a524a9e39cc1ce51a3863107),(285,p 0xa94a4884203863105),(286,p 0x294a108405),(2857,p 0x14a503)] [])
theorem t918_ok : checkTreeNode 11 72 5 [0,1,0,0,2,4,0,0,3,0] [] [] t918 = true := by
  decide +kernel
def t917 : CertTree := (.dual 10002 [(370,p 0x54a524aaa990628831068c310d),(618,p 0x54a524aaa88e628731058a310b),(61,p 0xa94a4933cd18c50c6205),(247,p 0x1529492678c6305),(432,p 0x1529492278c6305),(247,p 0x54a52488e7385),(62,p 0x152949108405),(617,p 0x294a108405),(679,p 0x14a505)] [])
theorem t917_ok : checkTreeNode 11 72 5 [0,1,0,4,2,0,0,0,3,0] [] [] t917 = true := by
  decide +kernel
def t916 : CertTree := (.dual 10001 [(667,p 0x54a524aaa890628d14830a410b),(666,p 0x54a524aa678e628b14830a4107),(1334,p 0x54a52489e68c6287),(666,p 0x14a503)] [])
theorem t916_ok : checkTreeNode 11 72 5 [0,1,4,0,2,0,0,0,3,0] [] [] t916 = true := by
  decide +kernel
def t915 : CertTree := (.advance 0 2 t3978)
theorem t915_ok : checkTreeNode 11 72 5 [4,1,0,0,2,0,0,0,3,0] [] [] t915 = true := by
  dsimp only [t915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3978_ok]
  decide +kernel
end Pure11L72
