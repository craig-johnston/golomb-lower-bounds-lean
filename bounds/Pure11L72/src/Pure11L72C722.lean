import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229995 : CertTree := (.conflictDup 3 5 7 10)
theorem t229995_ok : checkTreeNode 11 72 18 [1,9,6,14,8,4,7,17,2,3] [13] [] t229995 = true := by
  decide +kernel
def t229994 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229994_ok : checkTreeNode 11 72 18 [1,9,6,14,8,4,7,0,2,3] [17,13] [] t229994 = true := by
  decide +kernel
def t229993 : CertTree := (.conflictDup 4 7 7 9)
theorem t229993_ok : checkTreeNode 11 72 18 [1,9,6,14,7,4,8,17,2,3] [13] [] t229993 = true := by
  decide +kernel
def t229992 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229992_ok : checkTreeNode 11 72 18 [1,9,6,14,7,4,8,0,2,3] [17,13] [] t229992 = true := by
  decide +kernel
def t229991 : CertTree := (.conflictDup 1 4 7 10)
theorem t229991_ok : checkTreeNode 11 72 18 [1,9,6,7,14,4,8,17,2,3] [11] [] t229991 = true := by
  decide +kernel
def t229990 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229990_ok : checkTreeNode 11 72 18 [1,9,6,7,14,4,8,0,2,3] [17,11] [] t229990 = true := by
  decide +kernel
def t228970 : CertTree := (.conflictDup 1 4 6 10)
theorem t228970_ok : checkTreeNode 11 72 17 [1,9,14,6,7,4,8,16,2,3] [15] [] t228970 = true := by
  decide +kernel
def t228969 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228969_ok : checkTreeNode 11 72 17 [1,9,14,6,7,4,8,0,2,3] [16,15] [] t228969 = true := by
  decide +kernel
def t228968 : CertTree := (.conflictDup 2 5 6 10)
theorem t228968_ok : checkTreeNode 11 72 17 [1,8,16,6,7,4,14,10,2,3] [] [] t228968 = true := by
  decide +kernel
def t228967 : CertTree := (.dual 1 [] [])
theorem t228967_ok : checkTreeNode 11 72 17 [1,8,0,6,7,4,14,10,2,3] [16] [] t228967 = true := by
  decide +kernel
def t228966 : CertTree := (.conflictDup 2 6 6 10)
theorem t228966_ok : checkTreeNode 11 72 17 [1,8,14,6,7,4,16,10,2,3] [] [] t228966 = true := by
  decide +kernel
def t228965 : CertTree := (.dual 1 [] [])
theorem t228965_ok : checkTreeNode 11 72 17 [1,8,14,6,7,4,0,10,2,3] [16] [] t228965 = true := by
  decide +kernel
def t228964 : CertTree := (.branch false t229994 [(7,t229995)])
theorem t228964_ok : checkTreeNode 11 72 17 [1,9,6,14,8,4,7,0,2,3] [13] [] t228964 = true := by
  dsimp only [t228964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229994_ok,t229995_ok]
  decide +kernel
def t228963 : CertTree := (.branch false t229992 [(7,t229993)])
theorem t228963_ok : checkTreeNode 11 72 17 [1,9,6,14,7,4,8,0,2,3] [13] [] t228963 = true := by
  dsimp only [t228963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229992_ok,t229993_ok]
  decide +kernel
def t228962 : CertTree := (.branch false t229990 [(7,t229991)])
theorem t228962_ok : checkTreeNode 11 72 17 [1,9,6,7,14,4,8,0,2,3] [11] [] t228962 = true := by
  dsimp only [t228962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229990_ok,t229991_ok]
  decide +kernel
def t226725 : CertTree := (.conflictDup 2 4 7 10)
theorem t226725_ok : checkTreeNode 11 72 16 [1,9,14,6,7,4,8,15,2,3] [] [] t226725 = true := by
  decide +kernel
def t226724 : CertTree := (.branch false t228969 [(7,t228970)])
theorem t226724_ok : checkTreeNode 11 72 16 [1,9,14,6,7,4,8,0,2,3] [15] [] t226724 = true := by
  dsimp only [t226724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228969_ok,t228970_ok]
  decide +kernel
def t226723 : CertTree := (.conflictDup 3 6 7 9)
theorem t226723_ok : checkTreeNode 11 72 16 [1,9,0,6,7,4,8,15,2,3] [14] [] t226723 = true := by
  decide +kernel
def t226722 : CertTree := (.conflictDup 0 3 3 7)
theorem t226722_ok : checkTreeNode 11 72 16 [1,9,15,6,7,4,8,0,2,3] [14] [] t226722 = true := by
  decide +kernel
def t226721 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t226721_ok : checkTreeNode 11 72 16 [1,9,0,6,7,4,8,0,2,3] [15,14] [] t226721 = true := by
  decide +kernel
def t226720 : CertTree := (.branch false t228967 [(2,t228968)])
theorem t226720_ok : checkTreeNode 11 72 16 [1,8,0,6,7,4,14,10,2,3] [] [] t226720 = true := by
  dsimp only [t226720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228967_ok,t228968_ok]
  decide +kernel
def t226719 : CertTree := (.branch false t228965 [(6,t228966)])
theorem t226719_ok : checkTreeNode 11 72 16 [1,8,14,6,7,4,0,10,2,3] [] [] t226719 = true := by
  dsimp only [t226719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228965_ok,t228966_ok]
  decide +kernel
def t226718 : CertTree := (.conflictDup 3 5 7 10)
theorem t226718_ok : checkTreeNode 11 72 16 [1,9,7,6,14,4,8,15,2,3] [11] [] t226718 = true := by
  decide +kernel
def t226717 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226717_ok : checkTreeNode 11 72 16 [1,9,7,6,14,4,8,0,2,3] [15,11] [] t226717 = true := by
  decide +kernel
def t226716 : CertTree := (.conflictDup 3 6 7 10)
theorem t226716_ok : checkTreeNode 11 72 16 [1,7,11,6,10,4,9,15,2,3] [12] [] t226716 = true := by
  decide +kernel
def t226715 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226715_ok : checkTreeNode 11 72 16 [1,7,11,6,10,4,9,0,2,3] [15,12] [] t226715 = true := by
  decide +kernel
def t226714 : CertTree := (.advance 0 3 t228964)
theorem t226714_ok : checkTreeNode 11 72 16 [1,9,6,14,8,4,7,0,2,3] [13] [] t226714 = true := by
  dsimp only [t226714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228964_ok]
  decide +kernel
def t226713 : CertTree := (.advance 0 3 t228963)
theorem t226713_ok : checkTreeNode 11 72 16 [1,9,6,14,7,4,8,0,2,3] [13] [] t226713 = true := by
  dsimp only [t226713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228963_ok]
  decide +kernel
def t226712 : CertTree := (.advance 0 3 t228962)
theorem t226712_ok : checkTreeNode 11 72 16 [1,9,6,7,14,4,8,0,2,3] [11] [] t226712 = true := by
  dsimp only [t226712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228962_ok]
  decide +kernel
def t222317 : CertTree := (.conflictDup 4 7 7 10)
theorem t222317_ok : checkTreeNode 11 72 15 [1,9,0,6,7,4,8,14,2,3] [] [] t222317 = true := by
  decide +kernel
def t222316 : CertTree := (.branch false t226724 [(7,t226725)])
theorem t222316_ok : checkTreeNode 11 72 15 [1,9,14,6,7,4,8,0,2,3] [] [] t222316 = true := by
  dsimp only [t222316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226724_ok,t226725_ok]
  decide +kernel
def t222315 : CertTree := (.branch false t226721 [(2,t226722),(7,t226723)])
theorem t222315_ok : checkTreeNode 11 72 15 [1,9,0,6,7,4,8,0,2,3] [14] [] t222315 = true := by
  dsimp only [t222315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226721_ok,t226722_ok,t226723_ok]
  decide +kernel
def t222314 : CertTree := (.advance 7 10 t226720)
theorem t222314_ok : checkTreeNode 11 72 15 [1,8,0,6,7,4,14,10,2,3] [] [] t222314 = true := by
  dsimp only [t222314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226720_ok]
  decide +kernel
def t222313 : CertTree := (.advance 7 10 t226719)
theorem t222313_ok : checkTreeNode 11 72 15 [1,8,14,6,7,4,0,10,2,3] [] [] t222313 = true := by
  dsimp only [t222313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226719_ok]
  decide +kernel
def t222312 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222312_ok : checkTreeNode 11 72 15 [1,8,0,6,7,4,0,10,2,3] [14] [] t222312 = true := by
  decide +kernel
def t222311 : CertTree := (.conflictDup 1 3 7 9)
theorem t222311_ok : checkTreeNode 11 72 15 [1,9,7,6,0,4,8,14,2,3] [11] [] t222311 = true := by
  decide +kernel
def t222310 : CertTree := (.branch false t226717 [(7,t226718)])
theorem t222310_ok : checkTreeNode 11 72 15 [1,9,7,6,14,4,8,0,2,3] [11] [] t222310 = true := by
  dsimp only [t222310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226717_ok,t226718_ok]
  decide +kernel
def t222309 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t222309_ok : checkTreeNode 11 72 15 [1,9,7,6,0,4,8,0,2,3] [14,11] [] t222309 = true := by
  decide +kernel
def t222308 : CertTree := (.branch false t226715 [(7,t226716)])
theorem t222308_ok : checkTreeNode 11 72 15 [1,7,11,6,10,4,9,0,2,3] [12] [] t222308 = true := by
  dsimp only [t222308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226715_ok,t226716_ok]
  decide +kernel
def t222307 : CertTree := (.conflictDup 1 3 7 10)
theorem t222307_ok : checkTreeNode 11 72 15 [1,7,12,6,11,4,9,14,2,3] [10] [] t222307 = true := by
  decide +kernel
def t222306 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222306_ok : checkTreeNode 11 72 15 [1,7,12,6,11,4,9,0,2,3] [14,10] [] t222306 = true := by
  decide +kernel
def t222305 : CertTree := (.conflictDup 4 7 7 10)
theorem t222305_ok : checkTreeNode 11 72 15 [1,9,6,0,8,4,7,14,2,3] [13] [] t222305 = true := by
  decide +kernel
def t222304 : CertTree := (.advance 1 3 t226714)
theorem t222304_ok : checkTreeNode 11 72 15 [1,9,6,14,8,4,7,0,2,3] [13] [] t222304 = true := by
  dsimp only [t222304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226714_ok]
  decide +kernel
def t222303 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t222303_ok : checkTreeNode 11 72 15 [1,9,6,0,8,4,7,0,2,3] [14,13] [] t222303 = true := by
  decide +kernel
def t222302 : CertTree := (.conflictDup 4 7 7 10)
theorem t222302_ok : checkTreeNode 11 72 15 [1,9,6,0,7,4,8,14,2,3] [13] [] t222302 = true := by
  decide +kernel
def t222301 : CertTree := (.advance 1 3 t226713)
theorem t222301_ok : checkTreeNode 11 72 15 [1,9,6,14,7,4,8,0,2,3] [13] [] t222301 = true := by
  dsimp only [t222301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226713_ok]
  decide +kernel
def t222300 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t222300_ok : checkTreeNode 11 72 15 [1,9,6,0,7,4,8,0,2,3] [14,13] [] t222300 = true := by
  decide +kernel
def t222299 : CertTree := (.conflictDup 0 3 7 9)
theorem t222299_ok : checkTreeNode 11 72 15 [1,9,6,7,0,4,8,14,2,3] [11] [] t222299 = true := by
  decide +kernel
def t222298 : CertTree := (.advance 1 3 t226712)
theorem t222298_ok : checkTreeNode 11 72 15 [1,9,6,7,14,4,8,0,2,3] [11] [] t222298 = true := by
  dsimp only [t222298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226712_ok]
  decide +kernel
def t222297 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t222297_ok : checkTreeNode 11 72 15 [1,9,6,7,0,4,8,0,2,3] [14,11] [] t222297 = true := by
  decide +kernel
def t212095 : CertTree := (.conflictDup 0 4 6 10)
theorem t212095_ok : checkTreeNode 11 72 14 [1,10,8,6,0,4,13,7,2,3] [] [] t212095 = true := by
  decide +kernel
def t212094 : CertTree := (.conflictDup 0 3 3 5)
theorem t212094_ok : checkTreeNode 11 72 14 [1,10,8,6,13,4,0,7,2,3] [] [] t212094 = true := by
  decide +kernel
def t212093 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t212093_ok : checkTreeNode 11 72 14 [1,10,8,6,0,4,0,7,2,3] [13] [] t212093 = true := by
  decide +kernel
def t212092 : CertTree := (.conflictDup 3 6 7 10)
theorem t212092_ok : checkTreeNode 11 72 14 [1,9,0,6,8,4,7,13,2,3] [] [] t212092 = true := by
  decide +kernel
def t212091 : CertTree := (.conflictDup 2 4 4 7)
theorem t212091_ok : checkTreeNode 11 72 14 [1,9,13,6,8,4,7,0,2,3] [] [] t212091 = true := by
  decide +kernel
def t212090 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t212090_ok : checkTreeNode 11 72 14 [1,9,0,6,8,4,7,0,2,3] [13] [] t212090 = true := by
  decide +kernel
def t212089 : CertTree := (.conflictDup 0 3 7 10)
theorem t212089_ok : checkTreeNode 11 72 14 [1,9,8,6,0,4,7,13,2,3] [12] [] t212089 = true := by
  decide +kernel
def t212088 : CertTree := (.conflictDup 0 4 4 7)
theorem t212088_ok : checkTreeNode 11 72 14 [1,9,8,6,13,4,7,0,2,3] [12] [] t212088 = true := by
  decide +kernel
def t212087 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t212087_ok : checkTreeNode 11 72 14 [1,9,8,6,0,4,7,0,2,3] [13,12] [] t212087 = true := by
  decide +kernel
def t212086 : CertTree := (.conflictDup 3 5 6 9)
theorem t212086_ok : checkTreeNode 11 72 14 [1,8,0,6,13,4,7,10,2,3] [] [] t212086 = true := by
  decide +kernel
def t212085 : CertTree := (.conflictDup 0 3 6 10)
theorem t212085_ok : checkTreeNode 11 72 14 [1,8,13,6,0,4,7,10,2,3] [] [] t212085 = true := by
  decide +kernel
def t212084 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t212084_ok : checkTreeNode 11 72 14 [1,8,0,6,0,4,7,10,2,3] [13] [] t212084 = true := by
  decide +kernel
def t212083 : CertTree := (.conflictDup 3 6 6 8)
theorem t212083_ok : checkTreeNode 11 72 14 [1,8,0,6,10,4,7,13,2,3] [12] [] t212083 = true := by
  decide +kernel
def t212082 : CertTree := (.conflictDup 1 3 4 7)
theorem t212082_ok : checkTreeNode 11 72 14 [1,8,13,6,10,4,7,0,2,3] [12] [] t212082 = true := by
  decide +kernel
def t212081 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212081_ok : checkTreeNode 11 72 14 [1,8,0,6,10,4,7,0,2,3] [13,12] [] t212081 = true := by
  decide +kernel
def t212080 : CertTree := (.conflictDup 1 3 7 10)
theorem t212080_ok : checkTreeNode 11 72 14 [1,8,10,6,0,4,7,13,2,3] [12] [] t212080 = true := by
  decide +kernel
def t212079 : CertTree := (.conflictDup 1 4 4 7)
theorem t212079_ok : checkTreeNode 11 72 14 [1,8,10,6,13,4,7,0,2,3] [12] [] t212079 = true := by
  decide +kernel
def t212078 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t212078_ok : checkTreeNode 11 72 14 [1,8,10,6,0,4,7,0,2,3] [13,12] [] t212078 = true := by
  decide +kernel
def t212077 : CertTree := (.branch false t222315 [(2,t222316),(7,t222317)])
theorem t212077_ok : checkTreeNode 11 72 14 [1,9,0,6,7,4,8,0,2,3] [] [] t212077 = true := by
  dsimp only [t212077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222315_ok,t222316_ok,t222317_ok]
  decide +kernel
def t212076 : CertTree := (.branch false t222312 [(2,t222313),(6,t222314)])
theorem t212076_ok : checkTreeNode 11 72 14 [1,8,0,6,7,4,0,10,2,3] [] [] t212076 = true := by
  dsimp only [t212076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222312_ok,t222313_ok,t222314_ok]
  decide +kernel
def t212075 : CertTree := (.branch false t222309 [(4,t222310),(7,t222311)])
theorem t212075_ok : checkTreeNode 11 72 14 [1,9,7,6,0,4,8,0,2,3] [11] [] t212075 = true := by
  dsimp only [t212075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222309_ok,t222310_ok,t222311_ok]
  decide +kernel
def t212074 : CertTree := (.advance 4 6 t222308)
theorem t212074_ok : checkTreeNode 11 72 14 [1,7,11,6,10,4,9,0,2,3] [12] [] t212074 = true := by
  dsimp only [t212074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222308_ok]
  decide +kernel
def t212073 : CertTree := (.branch false t222306 [(7,t222307)])
theorem t212073_ok : checkTreeNode 11 72 14 [1,7,12,6,11,4,9,0,2,3] [10] [] t212073 = true := by
  dsimp only [t212073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222306_ok,t222307_ok]
  decide +kernel
def t212072 : CertTree := (.conflictDup 0 4 6 10)
theorem t212072_ok : checkTreeNode 11 72 14 [1,10,6,8,0,4,13,7,2,3] [] [] t212072 = true := by
  decide +kernel
def t212071 : CertTree := (.conflictDup 0 3 4 6)
theorem t212071_ok : checkTreeNode 11 72 14 [1,10,6,8,13,4,0,7,2,3] [] [] t212071 = true := by
  decide +kernel
def t212070 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t212070_ok : checkTreeNode 11 72 14 [1,10,6,8,0,4,0,7,2,3] [13] [] t212070 = true := by
  decide +kernel
def t212069 : CertTree := (.conflictDup 1 3 7 9)
theorem t212069_ok : checkTreeNode 11 72 14 [1,9,6,0,8,4,7,13,2,3] [] [] t212069 = true := by
  decide +kernel
def t212068 : CertTree := (.conflictDup 2 4 4 7)
theorem t212068_ok : checkTreeNode 11 72 14 [1,9,6,13,8,4,7,0,2,3] [] [] t212068 = true := by
  decide +kernel
def t212067 : CertTree := (.branch false t222303 [(3,t222304),(7,t222305)])
theorem t212067_ok : checkTreeNode 11 72 14 [1,9,6,0,8,4,7,0,2,3] [13] [] t212067 = true := by
  dsimp only [t212067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222303_ok,t222304_ok,t222305_ok]
  decide +kernel
def t212066 : CertTree := (.conflictDup 1 3 7 9)
theorem t212066_ok : checkTreeNode 11 72 14 [1,9,6,8,0,4,7,13,2,3] [12] [] t212066 = true := by
  decide +kernel
def t212065 : CertTree := (.conflictDup 0 4 4 7)
theorem t212065_ok : checkTreeNode 11 72 14 [1,9,6,8,13,4,7,0,2,3] [12] [] t212065 = true := by
  decide +kernel
def t212064 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t212064_ok : checkTreeNode 11 72 14 [1,9,6,8,0,4,7,0,2,3] [13,12] [] t212064 = true := by
  decide +kernel
def t212063 : CertTree := (.conflictDup 1 3 7 9)
theorem t212063_ok : checkTreeNode 11 72 14 [1,9,6,0,7,4,8,13,2,3] [] [] t212063 = true := by
  decide +kernel
def t212062 : CertTree := (.conflictDup 2 4 4 7)
theorem t212062_ok : checkTreeNode 11 72 14 [1,9,6,13,7,4,8,0,2,3] [] [] t212062 = true := by
  decide +kernel
def t212061 : CertTree := (.branch false t222300 [(3,t222301),(7,t222302)])
theorem t212061_ok : checkTreeNode 11 72 14 [1,9,6,0,7,4,8,0,2,3] [13] [] t212061 = true := by
  dsimp only [t212061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222300_ok,t222301_ok,t222302_ok]
  decide +kernel
def t212060 : CertTree := (.branch false t222297 [(4,t222298),(7,t222299)])
theorem t212060_ok : checkTreeNode 11 72 14 [1,9,6,7,0,4,8,0,2,3] [11] [] t212060 = true := by
  dsimp only [t212060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222297_ok,t222298_ok,t222299_ok]
  decide +kernel
def t191849 : CertTree := (.branch false t212093 [(4,t212094),(6,t212095)])
theorem t191849_ok : checkTreeNode 11 72 13 [1,10,8,6,0,4,0,7,2,3] [] [] t191849 = true := by
  dsimp only [t191849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212093_ok,t212094_ok,t212095_ok]
  decide +kernel
def t191848 : CertTree := (.branch false t212090 [(2,t212091),(7,t212092)])
theorem t191848_ok : checkTreeNode 11 72 13 [1,9,0,6,8,4,7,0,2,3] [] [] t191848 = true := by
  dsimp only [t191848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212090_ok,t212091_ok,t212092_ok]
  decide +kernel
def t191847 : CertTree := (.conflictDup 1 3 7 10)
theorem t191847_ok : checkTreeNode 11 72 13 [1,9,8,6,0,4,7,12,2,3] [] [] t191847 = true := by
  decide +kernel
def t191846 : CertTree := (.conflictDup 1 4 4 7)
theorem t191846_ok : checkTreeNode 11 72 13 [1,9,8,6,12,4,7,0,2,3] [] [] t191846 = true := by
  decide +kernel
def t191845 : CertTree := (.branch false t212087 [(4,t212088),(7,t212089)])
theorem t191845_ok : checkTreeNode 11 72 13 [1,9,8,6,0,4,7,0,2,3] [12] [] t191845 = true := by
  dsimp only [t191845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212087_ok,t212088_ok,t212089_ok]
  decide +kernel
def t191844 : CertTree := (.branch false t212084 [(2,t212085),(4,t212086)])
theorem t191844_ok : checkTreeNode 11 72 13 [1,8,0,6,0,4,7,10,2,3] [] [] t191844 = true := by
  dsimp only [t191844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212084_ok,t212085_ok,t212086_ok]
  decide +kernel
def t191843 : CertTree := (.conflictDup 4 6 7 9)
theorem t191843_ok : checkTreeNode 11 72 13 [1,8,0,6,10,4,7,12,2,3] [] [] t191843 = true := by
  decide +kernel
def t191842 : CertTree := (.conflictDup 0 3 4 7)
theorem t191842_ok : checkTreeNode 11 72 13 [1,8,12,6,10,4,7,0,2,3] [] [] t191842 = true := by
  decide +kernel
def t191841 : CertTree := (.branch false t212081 [(2,t212082),(7,t212083)])
theorem t191841_ok : checkTreeNode 11 72 13 [1,8,0,6,10,4,7,0,2,3] [12] [] t191841 = true := by
  dsimp only [t191841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212081_ok,t212082_ok,t212083_ok]
  decide +kernel
def t191840 : CertTree := (.conflictDup 1 4 6 10)
theorem t191840_ok : checkTreeNode 11 72 13 [1,8,10,6,0,4,7,12,2,3] [] [] t191840 = true := by
  decide +kernel
def t191839 : CertTree := (.conflictDup 2 4 4 6)
theorem t191839_ok : checkTreeNode 11 72 13 [1,8,10,6,12,4,7,0,2,3] [] [] t191839 = true := by
  decide +kernel
def t191838 : CertTree := (.branch false t212078 [(4,t212079),(7,t212080)])
theorem t191838_ok : checkTreeNode 11 72 13 [1,8,10,6,0,4,7,0,2,3] [12] [] t191838 = true := by
  dsimp only [t191838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212078_ok,t212079_ok,t212080_ok]
  decide +kernel
def t191837 : CertTree := (.advance 3 5 t212077)
theorem t191837_ok : checkTreeNode 11 72 13 [1,9,0,6,7,4,8,0,2,3] [] [] t191837 = true := by
  dsimp only [t191837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212077_ok]
  decide +kernel
def t191836 : CertTree := (.advance 3 5 t212076)
theorem t191836_ok : checkTreeNode 11 72 13 [1,8,0,6,7,4,0,10,2,3] [] [] t191836 = true := by
  dsimp only [t191836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212076_ok]
  decide +kernel
def t191835 : CertTree := (.conflictDup 3 6 7 10)
theorem t191835_ok : checkTreeNode 11 72 13 [1,8,0,6,7,4,10,12,2,3] [] [] t191835 = true := by
  decide +kernel
def t191834 : CertTree := (.conflictDup 0 3 4 7)
theorem t191834_ok : checkTreeNode 11 72 13 [1,8,12,6,7,4,10,0,2,3] [] [] t191834 = true := by
  decide +kernel
def t191833 : CertTree := (.dual 2 [(1,p 0x942018c6),(1,p 0x18c6)] [])
theorem t191833_ok : checkTreeNode 11 72 13 [1,8,0,6,7,4,10,0,2,3] [12] [] t191833 = true := by
  decide +kernel
def t191832 : CertTree := (.conflictDup 3 6 7 10)
theorem t191832_ok : checkTreeNode 11 72 13 [1,8,10,6,7,4,0,12,2,3] [] [] t191832 = true := by
  decide +kernel
def t191831 : CertTree := (.conflictDup 2 4 5 7)
theorem t191831_ok : checkTreeNode 11 72 13 [1,8,10,6,7,4,12,0,2,3] [] [] t191831 = true := by
  decide +kernel
def t191830 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t191830_ok : checkTreeNode 11 72 13 [1,8,10,6,7,4,0,0,2,3] [12] [] t191830 = true := by
  decide +kernel
def t191829 : CertTree := (.advance 2 4 t212075)
theorem t191829_ok : checkTreeNode 11 72 13 [1,9,7,6,0,4,8,0,2,3] [11] [] t191829 = true := by
  dsimp only [t191829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212075_ok]
  decide +kernel
def t191828 : CertTree := (.conflictDup 1 4 6 9)
theorem t191828_ok : checkTreeNode 11 72 13 [1,7,10,6,0,4,12,9,2,3] [] [] t191828 = true := by
  decide +kernel
def t191827 : CertTree := (.conflictDup 2 4 4 6)
theorem t191827_ok : checkTreeNode 11 72 13 [1,7,10,6,12,4,0,9,2,3] [] [] t191827 = true := by
  decide +kernel
def t191826 : CertTree := (.dual 2 [(1,p 0x3c7398314a)] [])
theorem t191826_ok : checkTreeNode 11 72 13 [1,7,10,6,0,4,0,9,2,3] [12] [] t191826 = true := by
  decide +kernel
def t191825 : CertTree := (.conflictDup 2 4 7 10)
theorem t191825_ok : checkTreeNode 11 72 13 [1,7,11,6,10,4,9,12,2,3] [] [] t191825 = true := by
  decide +kernel
def t191824 : CertTree := (.advance 5 7 t212074)
theorem t191824_ok : checkTreeNode 11 72 13 [1,7,11,6,10,4,9,0,2,3] [12] [] t191824 = true := by
  dsimp only [t191824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212074_ok]
  decide +kernel
def t191823 : CertTree := (.conflictDup 4 6 7 9)
theorem t191823_ok : checkTreeNode 11 72 13 [1,7,0,6,10,4,9,12,2,3] [11] [] t191823 = true := by
  decide +kernel
def t191822 : CertTree := (.conflictDup 0 3 3 6)
theorem t191822_ok : checkTreeNode 11 72 13 [1,7,12,6,10,4,9,0,2,3] [11] [] t191822 = true := by
  decide +kernel
def t191821 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191821_ok : checkTreeNode 11 72 13 [1,7,0,6,10,4,9,0,2,3] [12,11] [] t191821 = true := by
  decide +kernel
def t191820 : CertTree := (.conflictDup 1 3 7 10)
theorem t191820_ok : checkTreeNode 11 72 13 [1,7,10,6,0,4,9,12,2,3] [11] [] t191820 = true := by
  decide +kernel
def t191819 : CertTree := (.conflictDup 2 4 4 6)
theorem t191819_ok : checkTreeNode 11 72 13 [1,7,10,6,12,4,9,0,2,3] [11] [] t191819 = true := by
  decide +kernel
def t191818 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191818_ok : checkTreeNode 11 72 13 [1,7,10,6,0,4,9,0,2,3] [12,11] [] t191818 = true := by
  decide +kernel
def t191817 : CertTree := (.conflictDup 3 5 7 10)
theorem t191817_ok : checkTreeNode 11 72 13 [1,7,0,6,11,4,9,12,2,3] [10] [] t191817 = true := by
  decide +kernel
def t191816 : CertTree := (.advance 5 7 t212073)
theorem t191816_ok : checkTreeNode 11 72 13 [1,7,12,6,11,4,9,0,2,3] [10] [] t191816 = true := by
  dsimp only [t191816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212073_ok]
  decide +kernel
def t191815 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191815_ok : checkTreeNode 11 72 13 [1,7,0,6,11,4,9,0,2,3] [12,10] [] t191815 = true := by
  decide +kernel
def t191814 : CertTree := (.conflictDup 2 4 7 10)
theorem t191814_ok : checkTreeNode 11 72 13 [1,7,11,6,0,4,9,12,2,3] [10] [] t191814 = true := by
  decide +kernel
def t191813 : CertTree := (.conflictDup 0 4 4 7)
theorem t191813_ok : checkTreeNode 11 72 13 [1,7,11,6,12,4,9,0,2,3] [10] [] t191813 = true := by
  decide +kernel
def t191812 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191812_ok : checkTreeNode 11 72 13 [1,7,11,6,0,4,9,0,2,3] [12,10] [] t191812 = true := by
  decide +kernel
def t191811 : CertTree := (.conflictDup 5 7 7 9)
theorem t191811_ok : checkTreeNode 11 72 13 [1,7,0,6,9,4,10,12,2,3] [11] [] t191811 = true := by
  decide +kernel
def t191810 : CertTree := (.conflictDup 1 3 3 6)
theorem t191810_ok : checkTreeNode 11 72 13 [1,7,12,6,9,4,10,0,2,3] [11] [] t191810 = true := by
  decide +kernel
def t191809 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191809_ok : checkTreeNode 11 72 13 [1,7,0,6,9,4,10,0,2,3] [12,11] [] t191809 = true := by
  decide +kernel
def t191808 : CertTree := (.conflictDup 0 3 7 10)
theorem t191808_ok : checkTreeNode 11 72 13 [1,7,9,6,0,4,10,12,2,3] [11] [] t191808 = true := by
  decide +kernel
def t191807 : CertTree := (.conflictDup 1 3 4 6)
theorem t191807_ok : checkTreeNode 11 72 13 [1,7,9,6,12,4,10,0,2,3] [11] [] t191807 = true := by
  decide +kernel
def t191806 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191806_ok : checkTreeNode 11 72 13 [1,7,9,6,0,4,10,0,2,3] [12,11] [] t191806 = true := by
  decide +kernel
def t191805 : CertTree := (.conflictDup 3 5 7 10)
theorem t191805_ok : checkTreeNode 11 72 13 [1,7,0,6,11,4,10,12,2,3] [9] [] t191805 = true := by
  decide +kernel
def t191804 : CertTree := (.conflictDup 1 4 4 7)
theorem t191804_ok : checkTreeNode 11 72 13 [1,7,12,6,11,4,10,0,2,3] [9] [] t191804 = true := by
  decide +kernel
def t191803 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191803_ok : checkTreeNode 11 72 13 [1,7,0,6,11,4,10,0,2,3] [12,9] [] t191803 = true := by
  decide +kernel
def t191802 : CertTree := (.conflictDup 2 4 7 10)
theorem t191802_ok : checkTreeNode 11 72 13 [1,7,11,6,0,4,10,12,2,3] [9] [] t191802 = true := by
  decide +kernel
def t191801 : CertTree := (.conflictDup 1 3 3 5)
theorem t191801_ok : checkTreeNode 11 72 13 [1,7,11,6,12,4,10,0,2,3] [9] [] t191801 = true := by
  decide +kernel
def t191800 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191800_ok : checkTreeNode 11 72 13 [1,7,11,6,0,4,10,0,2,3] [12,9] [] t191800 = true := by
  decide +kernel
def t191799 : CertTree := (.conflictDup 4 6 7 9)
theorem t191799_ok : checkTreeNode 11 72 13 [1,7,0,6,10,4,11,12,2,3] [9] [] t191799 = true := by
  decide +kernel
def t191798 : CertTree := (.conflictDup 1 4 4 7)
theorem t191798_ok : checkTreeNode 11 72 13 [1,7,12,6,10,4,11,0,2,3] [9] [] t191798 = true := by
  decide +kernel
def t191797 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191797_ok : checkTreeNode 11 72 13 [1,7,0,6,10,4,11,0,2,3] [12,9] [] t191797 = true := by
  decide +kernel
def t191796 : CertTree := (.branch false t212070 [(4,t212071),(6,t212072)])
theorem t191796_ok : checkTreeNode 11 72 13 [1,10,6,8,0,4,0,7,2,3] [] [] t191796 = true := by
  dsimp only [t191796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212070_ok,t212071_ok,t212072_ok]
  decide +kernel
def t191795 : CertTree := (.branch false t212067 [(3,t212068),(7,t212069)])
theorem t191795_ok : checkTreeNode 11 72 13 [1,9,6,0,8,4,7,0,2,3] [] [] t191795 = true := by
  dsimp only [t191795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212067_ok,t212068_ok,t212069_ok]
  decide +kernel
def t191794 : CertTree := (.conflictDup 2 4 7 9)
theorem t191794_ok : checkTreeNode 11 72 13 [1,9,6,8,0,4,7,12,2,3] [] [] t191794 = true := by
  decide +kernel
def t191793 : CertTree := (.conflictDup 1 4 4 7)
theorem t191793_ok : checkTreeNode 11 72 13 [1,9,6,8,12,4,7,0,2,3] [] [] t191793 = true := by
  decide +kernel
def t191792 : CertTree := (.branch false t212064 [(4,t212065),(7,t212066)])
theorem t191792_ok : checkTreeNode 11 72 13 [1,9,6,8,0,4,7,0,2,3] [12] [] t191792 = true := by
  dsimp only [t191792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212064_ok,t212065_ok,t212066_ok]
  decide +kernel
def t191791 : CertTree := (.conflictDup 1 3 7 9)
theorem t191791_ok : checkTreeNode 11 72 13 [1,8,6,10,0,4,7,12,2,3] [] [] t191791 = true := by
  decide +kernel
def t191790 : CertTree := (.conflictDup 2 4 4 6)
theorem t191790_ok : checkTreeNode 11 72 13 [1,8,6,10,12,4,7,0,2,3] [] [] t191790 = true := by
  decide +kernel
def t191789 : CertTree := (.dual 2 [(1,p 0x9420314a)] [])
theorem t191789_ok : checkTreeNode 11 72 13 [1,8,6,10,0,4,7,0,2,3] [12] [] t191789 = true := by
  decide +kernel
def t191788 : CertTree := (.conflictDup 2 5 6 9)
theorem t191788_ok : checkTreeNode 11 72 13 [1,0,6,9,7,4,12,8,2,3] [] [] t191788 = true := by
  decide +kernel
def t191787 : CertTree := (.conflictDup 0 2 7 10)
theorem t191787_ok : checkTreeNode 11 72 13 [1,12,6,9,7,4,0,8,2,3] [] [] t191787 = true := by
  decide +kernel
def t191786 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191786_ok : checkTreeNode 11 72 13 [1,0,6,9,7,4,0,8,2,3] [12] [] t191786 = true := by
  decide +kernel
def t191785 : CertTree := (.branch false t212061 [(3,t212062),(7,t212063)])
theorem t191785_ok : checkTreeNode 11 72 13 [1,9,6,0,7,4,8,0,2,3] [] [] t191785 = true := by
  dsimp only [t191785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212061_ok,t212062_ok,t212063_ok]
  decide +kernel
def t191784 : CertTree := (.conflictDup 3 5 7 10)
theorem t191784_ok : checkTreeNode 11 72 13 [1,8,6,10,7,4,0,12,2,3] [] [] t191784 = true := by
  decide +kernel
def t191783 : CertTree := (.conflictDup 2 4 5 7)
theorem t191783_ok : checkTreeNode 11 72 13 [1,8,6,10,7,4,12,0,2,3] [] [] t191783 = true := by
  decide +kernel
def t191782 : CertTree := (.dual 2 [(1,p 0x2639ce)] [])
theorem t191782_ok : checkTreeNode 11 72 13 [1,8,6,10,7,4,0,0,2,3] [12] [] t191782 = true := by
  decide +kernel
def t191781 : CertTree := (.advance 2 4 t212060)
theorem t191781_ok : checkTreeNode 11 72 13 [1,9,6,7,0,4,8,0,2,3] [11] [] t191781 = true := by
  dsimp only [t191781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212060_ok]
  decide +kernel
def t162467 : CertTree := (.advance 7 10 t191849)
theorem t162467_ok : checkTreeNode 11 72 12 [1,10,8,6,0,4,0,7,2,3] [] [] t162467 = true := by
  dsimp only [t162467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191849_ok]
  decide +kernel
def t162466 : CertTree := (.advance 4 6 t191848)
theorem t162466_ok : checkTreeNode 11 72 12 [1,9,0,6,8,4,7,0,2,3] [] [] t162466 = true := by
  dsimp only [t162466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191848_ok]
  decide +kernel
def t162465 : CertTree := (.branch false t191845 [(4,t191846),(7,t191847)])
theorem t162465_ok : checkTreeNode 11 72 12 [1,9,8,6,0,4,7,0,2,3] [] [] t162465 = true := by
  dsimp only [t162465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191845_ok,t191846_ok,t191847_ok]
  decide +kernel
def t162464 : CertTree := (.advance 7 9 t191844)
theorem t162464_ok : checkTreeNode 11 72 12 [1,8,0,6,0,4,7,10,2,3] [] [] t162464 = true := by
  dsimp only [t162464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191844_ok]
  decide +kernel
def t162463 : CertTree := (.branch false t191841 [(2,t191842),(7,t191843)])
theorem t162463_ok : checkTreeNode 11 72 12 [1,8,0,6,10,4,7,0,2,3] [] [] t162463 = true := by
  dsimp only [t162463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191841_ok,t191842_ok,t191843_ok]
  decide +kernel
def t162462 : CertTree := (.branch false t191838 [(4,t191839),(7,t191840)])
theorem t162462_ok : checkTreeNode 11 72 12 [1,8,10,6,0,4,7,0,2,3] [] [] t162462 = true := by
  dsimp only [t162462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191838_ok,t191839_ok,t191840_ok]
  decide +kernel
def t162461 : CertTree := (.advance 5 7 t191837)
theorem t162461_ok : checkTreeNode 11 72 12 [1,9,0,6,7,4,8,0,2,3] [] [] t162461 = true := by
  dsimp only [t162461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191837_ok]
  decide +kernel
def t162460 : CertTree := (.advance 7 9 t191836)
theorem t162460_ok : checkTreeNode 11 72 12 [1,8,0,6,7,4,0,10,2,3] [] [] t162460 = true := by
  dsimp only [t162460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191836_ok]
  decide +kernel
def t162459 : CertTree := (.branch false t191833 [(2,t191834),(7,t191835)])
theorem t162459_ok : checkTreeNode 11 72 12 [1,8,0,6,7,4,10,0,2,3] [] [] t162459 = true := by
  dsimp only [t162459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191833_ok,t191834_ok,t191835_ok]
  decide +kernel
def t162458 : CertTree := (.branch false t191830 [(6,t191831),(7,t191832)])
theorem t162458_ok : checkTreeNode 11 72 12 [1,8,10,6,7,4,0,0,2,3] [] [] t162458 = true := by
  dsimp only [t162458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191830_ok,t191831_ok,t191832_ok]
  decide +kernel
def t162457 : CertTree := (.conflictDup 1 3 7 10)
theorem t162457_ok : checkTreeNode 11 72 12 [1,9,7,6,0,4,8,11,2,3] [] [] t162457 = true := by
  decide +kernel
def t162456 : CertTree := (.conflictDup 0 4 4 7)
theorem t162456_ok : checkTreeNode 11 72 12 [1,9,7,6,11,4,8,0,2,3] [] [] t162456 = true := by
  decide +kernel
def t162455 : CertTree := (.advance 5 7 t191829)
theorem t162455_ok : checkTreeNode 11 72 12 [1,9,7,6,0,4,8,0,2,3] [11] [] t162455 = true := by
  dsimp only [t162455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191829_ok]
  decide +kernel
def t162454 : CertTree := (.conflictDup 1 3 7 10)
theorem t162454_ok : checkTreeNode 11 72 12 [1,9,7,6,8,4,0,11,2,3] [] [] t162454 = true := by
  decide +kernel
def t162453 : CertTree := (.conflictDup 0 4 4 7)
theorem t162453_ok : checkTreeNode 11 72 12 [1,9,7,6,8,4,11,0,2,3] [] [] t162453 = true := by
  decide +kernel
def t162452 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t162452_ok : checkTreeNode 11 72 12 [1,9,7,6,8,4,0,0,2,3] [11] [] t162452 = true := by
  decide +kernel
def t162451 : CertTree := (.conflictDup 0 3 7 10)
theorem t162451_ok : checkTreeNode 11 72 12 [1,8,7,6,0,4,10,11,2,3] [] [] t162451 = true := by
  decide +kernel
def t162450 : CertTree := (.conflictDup 1 3 4 6)
theorem t162450_ok : checkTreeNode 11 72 12 [1,8,7,6,11,4,10,0,2,3] [] [] t162450 = true := by
  decide +kernel
def t162449 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t162449_ok : checkTreeNode 11 72 12 [1,8,7,6,0,4,10,0,2,3] [11] [] t162449 = true := by
  decide +kernel
def t162448 : CertTree := (.branch false t191826 [(4,t191827),(6,t191828)])
theorem t162448_ok : checkTreeNode 11 72 12 [1,7,10,6,0,4,0,9,2,3] [] [] t162448 = true := by
  dsimp only [t162448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191826_ok,t191827_ok,t191828_ok]
  decide +kernel
def t162447 : CertTree := (.conflictDup 4 6 7 10)
theorem t162447_ok : checkTreeNode 11 72 12 [1,7,0,6,11,4,9,10,2,3] [] [] t162447 = true := by
  decide +kernel
def t162446 : CertTree := (.conflictDup 1 4 6 10)
theorem t162446_ok : checkTreeNode 11 72 12 [1,7,11,6,0,4,9,10,2,3] [] [] t162446 = true := by
  decide +kernel
def t162445 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t162445_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,9,10,2,3] [11] [] t162445 = true := by
  decide +kernel
def t162444 : CertTree := (.conflictDup 3 5 7 10)
theorem t162444_ok : checkTreeNode 11 72 12 [1,7,0,6,10,4,9,11,2,3] [] [] t162444 = true := by
  decide +kernel
def t162443 : CertTree := (.branch false t191824 [(7,t191825)])
theorem t162443_ok : checkTreeNode 11 72 12 [1,7,11,6,10,4,9,0,2,3] [] [] t162443 = true := by
  dsimp only [t162443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191824_ok,t191825_ok]
  decide +kernel
def t162442 : CertTree := (.branch false t191821 [(2,t191822),(7,t191823)])
theorem t162442_ok : checkTreeNode 11 72 12 [1,7,0,6,10,4,9,0,2,3] [11] [] t162442 = true := by
  dsimp only [t162442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191821_ok,t191822_ok,t191823_ok]
  decide +kernel
def t162441 : CertTree := (.conflictDup 2 4 7 10)
theorem t162441_ok : checkTreeNode 11 72 12 [1,7,10,6,0,4,9,11,2,3] [] [] t162441 = true := by
  decide +kernel
def t162440 : CertTree := (.conflictDup 0 4 4 7)
theorem t162440_ok : checkTreeNode 11 72 12 [1,7,10,6,11,4,9,0,2,3] [] [] t162440 = true := by
  decide +kernel
def t162439 : CertTree := (.branch false t191818 [(4,t191819),(7,t191820)])
theorem t162439_ok : checkTreeNode 11 72 12 [1,7,10,6,0,4,9,0,2,3] [11] [] t162439 = true := by
  dsimp only [t162439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191818_ok,t191819_ok,t191820_ok]
  decide +kernel
def t162438 : CertTree := (.conflictDup 5 7 7 9)
theorem t162438_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,9,11,2,3] [10] [] t162438 = true := by
  decide +kernel
def t162437 : CertTree := (.branch false t191815 [(2,t191816),(7,t191817)])
theorem t162437_ok : checkTreeNode 11 72 12 [1,7,0,6,11,4,9,0,2,3] [10] [] t162437 = true := by
  dsimp only [t162437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191815_ok,t191816_ok,t191817_ok]
  decide +kernel
def t162436 : CertTree := (.branch false t191812 [(4,t191813),(7,t191814)])
theorem t162436_ok : checkTreeNode 11 72 12 [1,7,11,6,0,4,9,0,2,3] [10] [] t162436 = true := by
  dsimp only [t162436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191812_ok,t191813_ok,t191814_ok]
  decide +kernel
def t162435 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t162435_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,9,0,2,3] [11,10] [] t162435 = true := by
  decide +kernel
def t162434 : CertTree := (.conflictDup 4 6 7 9)
theorem t162434_ok : checkTreeNode 11 72 12 [1,7,0,6,9,4,10,11,2,3] [] [] t162434 = true := by
  decide +kernel
def t162433 : CertTree := (.conflictDup 0 3 3 6)
theorem t162433_ok : checkTreeNode 11 72 12 [1,7,11,6,9,4,10,0,2,3] [] [] t162433 = true := by
  decide +kernel
def t162432 : CertTree := (.branch false t191809 [(2,t191810),(7,t191811)])
theorem t162432_ok : checkTreeNode 11 72 12 [1,7,0,6,9,4,10,0,2,3] [11] [] t162432 = true := by
  dsimp only [t162432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191809_ok,t191810_ok,t191811_ok]
  decide +kernel
def t162431 : CertTree := (.conflictDup 2 4 7 10)
theorem t162431_ok : checkTreeNode 11 72 12 [1,7,10,6,9,4,0,11,2,3] [] [] t162431 = true := by
  decide +kernel
def t162430 : CertTree := (.conflictDup 3 5 5 7)
theorem t162430_ok : checkTreeNode 11 72 12 [1,7,10,6,9,4,11,0,2,3] [] [] t162430 = true := by
  decide +kernel
def t162429 : CertTree := (.dual 9 [(1,p 0x153c739839ca),(2,p 0xa9e39cc)] [])
theorem t162429_ok : checkTreeNode 11 72 12 [1,7,10,6,9,4,0,0,2,3] [11] [] t162429 = true := by
  decide +kernel
def t162428 : CertTree := (.conflictDup 4 6 7 9)
theorem t162428_ok : checkTreeNode 11 72 12 [1,7,0,6,9,4,0,11,2,3] [10] [] t162428 = true := by
  decide +kernel
def t162427 : CertTree := (.conflictDup 3 5 5 7)
theorem t162427_ok : checkTreeNode 11 72 12 [1,7,0,6,9,4,11,0,2,3] [10] [] t162427 = true := by
  decide +kernel
def t162426 : CertTree := (.conflictDup 0 3 3 6)
theorem t162426_ok : checkTreeNode 11 72 12 [1,7,11,6,9,4,0,0,2,3] [10] [] t162426 = true := by
  decide +kernel
def t162425 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t162425_ok : checkTreeNode 11 72 12 [1,7,0,6,9,4,0,0,2,3] [11,10] [] t162425 = true := by
  decide +kernel
def t162424 : CertTree := (.conflictDup 1 3 7 10)
theorem t162424_ok : checkTreeNode 11 72 12 [1,7,9,6,0,4,10,11,2,3] [] [] t162424 = true := by
  decide +kernel
def t162423 : CertTree := (.conflictDup 2 4 4 6)
theorem t162423_ok : checkTreeNode 11 72 12 [1,7,9,6,11,4,10,0,2,3] [] [] t162423 = true := by
  decide +kernel
def t162422 : CertTree := (.branch false t191806 [(4,t191807),(7,t191808)])
theorem t162422_ok : checkTreeNode 11 72 12 [1,7,9,6,0,4,10,0,2,3] [11] [] t162422 = true := by
  dsimp only [t162422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191806_ok,t191807_ok,t191808_ok]
  decide +kernel
def t162421 : CertTree := (.conflictDup 5 7 7 10)
theorem t162421_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,11,10,2,3] [9] [] t162421 = true := by
  decide +kernel
def t162420 : CertTree := (.conflictDup 4 6 7 10)
theorem t162420_ok : checkTreeNode 11 72 12 [1,7,0,6,11,4,0,10,2,3] [9] [] t162420 = true := by
  decide +kernel
def t162419 : CertTree := (.dual 4 [(1,p 0x131ce61a3148)] [])
theorem t162419_ok : checkTreeNode 11 72 12 [1,7,11,6,0,4,0,10,2,3] [9] [] t162419 = true := by
  decide +kernel
def t162418 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t162418_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,0,10,2,3] [11,9] [] t162418 = true := by
  decide +kernel
def t162417 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t162417_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,10,11,2,3] [9] [] t162417 = true := by
  decide +kernel
def t162416 : CertTree := (.branch false t191803 [(2,t191804),(7,t191805)])
theorem t162416_ok : checkTreeNode 11 72 12 [1,7,0,6,11,4,10,0,2,3] [9] [] t162416 = true := by
  dsimp only [t162416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191803_ok,t191804_ok,t191805_ok]
  decide +kernel
def t162415 : CertTree := (.branch false t191800 [(4,t191801),(7,t191802)])
theorem t162415_ok : checkTreeNode 11 72 12 [1,7,11,6,0,4,10,0,2,3] [9] [] t162415 = true := by
  dsimp only [t162415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191800_ok,t191801_ok,t191802_ok]
  decide +kernel
def t162414 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t162414_ok : checkTreeNode 11 72 12 [1,7,0,6,0,4,10,0,2,3] [11,9] [] t162414 = true := by
  decide +kernel
def t162413 : CertTree := (.conflictDup 3 5 7 10)
theorem t162413_ok : checkTreeNode 11 72 12 [1,7,0,6,10,4,0,11,2,3] [9] [] t162413 = true := by
  decide +kernel
def t162412 : CertTree := (.branch false t191797 [(2,t191798),(7,t191799)])
theorem t162412_ok : checkTreeNode 11 72 12 [1,7,0,6,10,4,11,0,2,3] [9] [] t162412 = true := by
  dsimp only [t162412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191797_ok,t191798_ok,t191799_ok]
  decide +kernel
def t162411 : CertTree := (.dual 9 [(1,p 0x153c739839ca),(2,p 0xa9e39cc)] [])
theorem t162411_ok : checkTreeNode 11 72 12 [1,7,11,6,10,4,0,0,2,3] [9] [] t162411 = true := by
  decide +kernel
def t162410 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t162410_ok : checkTreeNode 11 72 12 [1,7,0,6,10,4,0,0,2,3] [11,9] [] t162410 = true := by
  decide +kernel
def t162409 : CertTree := (.advance 7 10 t191796)
theorem t162409_ok : checkTreeNode 11 72 12 [1,10,6,8,0,4,0,7,2,3] [] [] t162409 = true := by
  dsimp only [t162409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191796_ok]
  decide +kernel
def t162408 : CertTree := (.advance 4 6 t191795)
theorem t162408_ok : checkTreeNode 11 72 12 [1,9,6,0,8,4,7,0,2,3] [] [] t162408 = true := by
  dsimp only [t162408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191795_ok]
  decide +kernel
def t162407 : CertTree := (.branch false t191792 [(4,t191793),(7,t191794)])
theorem t162407_ok : checkTreeNode 11 72 12 [1,9,6,8,0,4,7,0,2,3] [] [] t162407 = true := by
  dsimp only [t162407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191792_ok,t191793_ok,t191794_ok]
  decide +kernel
def t162406 : CertTree := (.branch false t191789 [(4,t191790),(7,t191791)])
theorem t162406_ok : checkTreeNode 11 72 12 [1,8,6,10,0,4,7,0,2,3] [] [] t162406 = true := by
  dsimp only [t162406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191789_ok,t191790_ok,t191791_ok]
  decide +kernel
def t162405 : CertTree := (.branch false t191786 [(1,t191787),(6,t191788)])
theorem t162405_ok : checkTreeNode 11 72 12 [1,0,6,9,7,4,0,8,2,3] [] [] t162405 = true := by
  dsimp only [t162405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191786_ok,t191787_ok,t191788_ok]
  decide +kernel
def t162404 : CertTree := (.advance 5 7 t191785)
theorem t162404_ok : checkTreeNode 11 72 12 [1,9,6,0,7,4,8,0,2,3] [] [] t162404 = true := by
  dsimp only [t162404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191785_ok]
  decide +kernel
def t162403 : CertTree := (.branch false t191782 [(6,t191783),(7,t191784)])
theorem t162403_ok : checkTreeNode 11 72 12 [1,8,6,10,7,4,0,0,2,3] [] [] t162403 = true := by
  dsimp only [t162403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191782_ok,t191783_ok,t191784_ok]
  decide +kernel
def t162402 : CertTree := (.conflictDup 0 3 7 10)
theorem t162402_ok : checkTreeNode 11 72 12 [1,9,6,7,0,4,8,11,2,3] [] [] t162402 = true := by
  decide +kernel
def t162401 : CertTree := (.conflictDup 0 4 4 7)
theorem t162401_ok : checkTreeNode 11 72 12 [1,9,6,7,11,4,8,0,2,3] [] [] t162401 = true := by
  decide +kernel
def t162400 : CertTree := (.advance 5 7 t191781)
theorem t162400_ok : checkTreeNode 11 72 12 [1,9,6,7,0,4,8,0,2,3] [11] [] t162400 = true := by
  dsimp only [t162400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191781_ok]
  decide +kernel
def t126076 : CertTree := (.conflictDup 2 4 5 7)
theorem t126076_ok : checkTreeNode 11 72 11 [1,0,8,6,0,4,10,7,2,3] [] [] t126076 = true := by
  decide +kernel
def t126075 : CertTree := (.conflictDup 2 4 4 6)
theorem t126075_ok : checkTreeNode 11 72 11 [1,0,8,6,10,4,0,7,2,3] [] [] t126075 = true := by
  decide +kernel
def t126074 : CertTree := (.advance 0 2 t162467)
theorem t126074_ok : checkTreeNode 11 72 11 [1,10,8,6,0,4,0,7,2,3] [] [] t126074 = true := by
  dsimp only [t126074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162467_ok]
  decide +kernel
def t126073 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t126073_ok : checkTreeNode 11 72 11 [1,0,8,6,0,4,0,7,2,3] [10] [] t126073 = true := by
  decide +kernel
def t126072 : CertTree := (.conflictDup 2 4 7 10)
theorem t126072_ok : checkTreeNode 11 72 11 [1,0,9,6,8,4,7,10,2,3] [] [] t126072 = true := by
  decide +kernel
def t126071 : CertTree := (.conflictDup 0 2 5 7)
theorem t126071_ok : checkTreeNode 11 72 11 [1,10,9,6,8,4,7,0,2,3] [] [] t126071 = true := by
  decide +kernel
def t126070 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126070_ok : checkTreeNode 11 72 11 [1,0,9,6,8,4,7,0,2,3] [10] [] t126070 = true := by
  decide +kernel
def t126069 : CertTree := (.advance 5 7 t162466)
theorem t126069_ok : checkTreeNode 11 72 11 [1,9,0,6,8,4,7,0,2,3] [] [] t126069 = true := by
  dsimp only [t126069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162466_ok]
  decide +kernel
def t126068 : CertTree := (.conflictDup 3 5 7 10)
theorem t126068_ok : checkTreeNode 11 72 11 [1,0,8,6,9,4,7,10,2,3] [] [] t126068 = true := by
  decide +kernel
def t126067 : CertTree := (.conflictDup 0 2 5 7)
theorem t126067_ok : checkTreeNode 11 72 11 [1,10,8,6,9,4,7,0,2,3] [] [] t126067 = true := by
  decide +kernel
def t126066 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126066_ok : checkTreeNode 11 72 11 [1,0,8,6,9,4,7,0,2,3] [10] [] t126066 = true := by
  decide +kernel
def t126065 : CertTree := (.advance 5 7 t162465)
theorem t126065_ok : checkTreeNode 11 72 11 [1,9,8,6,0,4,7,0,2,3] [] [] t126065 = true := by
  dsimp only [t126065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162465_ok]
  decide +kernel
def t126064 : CertTree := (.advance 5 7 t162464)
theorem t126064_ok : checkTreeNode 11 72 11 [1,8,0,6,0,4,7,10,2,3] [] [] t126064 = true := by
  dsimp only [t126064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162464_ok]
  decide +kernel
def t126063 : CertTree := (.advance 5 7 t162463)
theorem t126063_ok : checkTreeNode 11 72 11 [1,8,0,6,10,4,7,0,2,3] [] [] t126063 = true := by
  dsimp only [t126063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162463_ok]
  decide +kernel
def t126062 : CertTree := (.advance 5 7 t162462)
theorem t126062_ok : checkTreeNode 11 72 11 [1,8,10,6,0,4,7,0,2,3] [] [] t126062 = true := by
  dsimp only [t126062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162462_ok]
  decide +kernel
def t126061 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2),(1,p 0x529418c6)] [])
theorem t126061_ok : checkTreeNode 11 72 11 [1,8,0,6,0,4,7,0,2,3] [10] [] t126061 = true := by
  decide +kernel
def t126060 : CertTree := (.conflictDup 2 4 7 10)
theorem t126060_ok : checkTreeNode 11 72 11 [1,0,9,6,7,4,8,10,2,3] [] [] t126060 = true := by
  decide +kernel
def t126059 : CertTree := (.conflictDup 1 3 4 7)
theorem t126059_ok : checkTreeNode 11 72 11 [1,10,9,6,7,4,8,0,2,3] [] [] t126059 = true := by
  decide +kernel
def t126058 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126058_ok : checkTreeNode 11 72 11 [1,0,9,6,7,4,8,0,2,3] [10] [] t126058 = true := by
  decide +kernel
def t126057 : CertTree := (.advance 4 6 t162461)
theorem t126057_ok : checkTreeNode 11 72 11 [1,9,0,6,7,4,8,0,2,3] [] [] t126057 = true := by
  dsimp only [t126057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162461_ok]
  decide +kernel
def t126056 : CertTree := (.advance 4 6 t162460)
theorem t126056_ok : checkTreeNode 11 72 11 [1,8,0,6,7,4,0,10,2,3] [] [] t126056 = true := by
  dsimp only [t126056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162460_ok]
  decide +kernel
def t126055 : CertTree := (.advance 4 6 t162459)
theorem t126055_ok : checkTreeNode 11 72 11 [1,8,0,6,7,4,10,0,2,3] [] [] t126055 = true := by
  dsimp only [t126055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162459_ok]
  decide +kernel
def t126054 : CertTree := (.advance 4 6 t162458)
theorem t126054_ok : checkTreeNode 11 72 11 [1,8,10,6,7,4,0,0,2,3] [] [] t126054 = true := by
  dsimp only [t126054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162458_ok]
  decide +kernel
def t126053 : CertTree := (.dual 2 [(1,p 0x4c739c18c6),(1,p 0x739c18c6)] [])
theorem t126053_ok : checkTreeNode 11 72 11 [1,8,0,6,7,4,0,0,2,3] [10] [] t126053 = true := by
  decide +kernel
def t126052 : CertTree := (.conflictDup 4 6 7 10)
theorem t126052_ok : checkTreeNode 11 72 11 [1,0,7,6,10,4,8,9,2,3] [] [] t126052 = true := by
  decide +kernel
def t126051 : CertTree := (.conflictDup 0 2 7 9)
theorem t126051_ok : checkTreeNode 11 72 11 [1,10,7,6,0,4,8,9,2,3] [] [] t126051 = true := by
  decide +kernel
def t126050 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t126050_ok : checkTreeNode 11 72 11 [1,0,7,6,0,4,8,9,2,3] [10] [] t126050 = true := by
  decide +kernel
def t126049 : CertTree := (.branch false t162455 [(4,t162456),(7,t162457)])
theorem t126049_ok : checkTreeNode 11 72 11 [1,9,7,6,0,4,8,0,2,3] [] [] t126049 = true := by
  dsimp only [t126049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162455_ok,t162456_ok,t162457_ok]
  decide +kernel
def t126048 : CertTree := (.branch false t162452 [(6,t162453),(7,t162454)])
theorem t126048_ok : checkTreeNode 11 72 11 [1,9,7,6,8,4,0,0,2,3] [] [] t126048 = true := by
  dsimp only [t126048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162452_ok,t162453_ok,t162454_ok]
  decide +kernel
def t126047 : CertTree := (.conflictDup 1 3 7 10)
theorem t126047_ok : checkTreeNode 11 72 11 [1,8,7,6,0,4,0,10,2,3] [] [] t126047 = true := by
  decide +kernel
def t126046 : CertTree := (.branch false t162449 [(4,t162450),(7,t162451)])
theorem t126046_ok : checkTreeNode 11 72 11 [1,8,7,6,0,4,10,0,2,3] [] [] t126046 = true := by
  dsimp only [t126046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162449_ok,t162450_ok,t162451_ok]
  decide +kernel
def t126045 : CertTree := (.conflictDup 0 3 3 5)
theorem t126045_ok : checkTreeNode 11 72 11 [1,8,7,6,10,4,0,0,2,3] [] [] t126045 = true := by
  decide +kernel
def t126044 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t126044_ok : checkTreeNode 11 72 11 [1,8,7,6,0,4,0,0,2,3] [10] [] t126044 = true := by
  decide +kernel
def t126043 : CertTree := (.conflictDup 5 7 7 10)
theorem t126043_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,10,9,2,3] [] [] t126043 = true := by
  decide +kernel
def t126042 : CertTree := (.conflictDup 4 6 7 10)
theorem t126042_ok : checkTreeNode 11 72 11 [1,7,0,6,10,4,0,9,2,3] [] [] t126042 = true := by
  decide +kernel
def t126041 : CertTree := (.advance 7 9 t162448)
theorem t126041_ok : checkTreeNode 11 72 11 [1,7,10,6,0,4,0,9,2,3] [] [] t126041 = true := by
  dsimp only [t126041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162448_ok]
  decide +kernel
def t126040 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t126040_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,0,9,2,3] [10] [] t126040 = true := by
  decide +kernel
def t126039 : CertTree := (.branch false t162445 [(2,t162446),(4,t162447)])
theorem t126039_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,9,10,2,3] [] [] t126039 = true := by
  dsimp only [t126039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162445_ok,t162446_ok,t162447_ok]
  decide +kernel
def t126038 : CertTree := (.branch false t162442 [(2,t162443),(7,t162444)])
theorem t126038_ok : checkTreeNode 11 72 11 [1,7,0,6,10,4,9,0,2,3] [] [] t126038 = true := by
  dsimp only [t126038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162442_ok,t162443_ok,t162444_ok]
  decide +kernel
def t126037 : CertTree := (.branch false t162439 [(4,t162440),(7,t162441)])
theorem t126037_ok : checkTreeNode 11 72 11 [1,7,10,6,0,4,9,0,2,3] [] [] t126037 = true := by
  dsimp only [t126037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162439_ok,t162440_ok,t162441_ok]
  decide +kernel
def t126036 : CertTree := (.branch false t162435 [(2,t162436),(4,t162437),(7,t162438)])
theorem t126036_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,9,0,2,3] [10] [] t126036 = true := by
  dsimp only [t126036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162435_ok,t162436_ok,t162437_ok,t162438_ok]
  decide +kernel
def t126035 : CertTree := (.conflictDup 3 5 7 10)
theorem t126035_ok : checkTreeNode 11 72 11 [1,7,0,6,9,4,0,10,2,3] [] [] t126035 = true := by
  decide +kernel
def t126034 : CertTree := (.branch false t162432 [(2,t162433),(7,t162434)])
theorem t126034_ok : checkTreeNode 11 72 11 [1,7,0,6,9,4,10,0,2,3] [] [] t126034 = true := by
  dsimp only [t126034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162432_ok,t162433_ok,t162434_ok]
  decide +kernel
def t126033 : CertTree := (.branch false t162429 [(6,t162430),(7,t162431)])
theorem t126033_ok : checkTreeNode 11 72 11 [1,7,10,6,9,4,0,0,2,3] [] [] t126033 = true := by
  dsimp only [t126033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162429_ok,t162430_ok,t162431_ok]
  decide +kernel
def t126032 : CertTree := (.branch false t162425 [(2,t162426),(6,t162427),(7,t162428)])
theorem t126032_ok : checkTreeNode 11 72 11 [1,7,0,6,9,4,0,0,2,3] [10] [] t126032 = true := by
  dsimp only [t126032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162425_ok,t162426_ok,t162427_ok,t162428_ok]
  decide +kernel
def t126031 : CertTree := (.conflictDup 2 4 7 10)
theorem t126031_ok : checkTreeNode 11 72 11 [1,7,9,6,0,4,0,10,2,3] [] [] t126031 = true := by
  decide +kernel
def t126030 : CertTree := (.branch false t162422 [(4,t162423),(7,t162424)])
theorem t126030_ok : checkTreeNode 11 72 11 [1,7,9,6,0,4,10,0,2,3] [] [] t126030 = true := by
  dsimp only [t126030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162422_ok,t162423_ok,t162424_ok]
  decide +kernel
def t126029 : CertTree := (.conflictDup 1 3 3 5)
theorem t126029_ok : checkTreeNode 11 72 11 [1,7,9,6,10,4,0,0,2,3] [] [] t126029 = true := by
  decide +kernel
def t126028 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t126028_ok : checkTreeNode 11 72 11 [1,7,9,6,0,4,0,0,2,3] [10] [] t126028 = true := by
  decide +kernel
def t126027 : CertTree := (.branch false t162418 [(2,t162419),(4,t162420),(6,t162421)])
theorem t126027_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,0,10,2,3] [9] [] t126027 = true := by
  dsimp only [t126027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162418_ok,t162419_ok,t162420_ok,t162421_ok]
  decide +kernel
def t126026 : CertTree := (.branch false t162414 [(2,t162415),(4,t162416),(7,t162417)])
theorem t126026_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,10,0,2,3] [9] [] t126026 = true := by
  dsimp only [t126026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162414_ok,t162415_ok,t162416_ok,t162417_ok]
  decide +kernel
def t126025 : CertTree := (.branch false t162410 [(2,t162411),(6,t162412),(7,t162413)])
theorem t126025_ok : checkTreeNode 11 72 11 [1,7,0,6,10,4,0,0,2,3] [9] [] t126025 = true := by
  dsimp only [t126025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162410_ok,t162411_ok,t162412_ok,t162413_ok]
  decide +kernel
def t126024 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t126024_ok : checkTreeNode 11 72 11 [1,7,10,6,0,4,0,0,2,3] [9] [] t126024 = true := by
  decide +kernel
def t126023 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t126023_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,0,0,2,3] [10,9] [] t126023 = true := by
  decide +kernel
def t126022 : CertTree := (.conflictDup 2 4 5 7)
theorem t126022_ok : checkTreeNode 11 72 11 [1,0,6,8,0,4,10,7,2,3] [] [] t126022 = true := by
  decide +kernel
def t126021 : CertTree := (.conflictDup 2 4 4 6)
theorem t126021_ok : checkTreeNode 11 72 11 [1,0,6,8,10,4,0,7,2,3] [] [] t126021 = true := by
  decide +kernel
def t126020 : CertTree := (.advance 0 2 t162409)
theorem t126020_ok : checkTreeNode 11 72 11 [1,10,6,8,0,4,0,7,2,3] [] [] t126020 = true := by
  dsimp only [t126020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162409_ok]
  decide +kernel
def t126019 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t126019_ok : checkTreeNode 11 72 11 [1,0,6,8,0,4,0,7,2,3] [10] [] t126019 = true := by
  decide +kernel
def t126018 : CertTree := (.conflictDup 2 4 7 10)
theorem t126018_ok : checkTreeNode 11 72 11 [1,0,6,9,8,4,7,10,2,3] [] [] t126018 = true := by
  decide +kernel
def t126017 : CertTree := (.conflictDup 0 2 5 7)
theorem t126017_ok : checkTreeNode 11 72 11 [1,10,6,9,8,4,7,0,2,3] [] [] t126017 = true := by
  decide +kernel
def t126016 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126016_ok : checkTreeNode 11 72 11 [1,0,6,9,8,4,7,0,2,3] [10] [] t126016 = true := by
  decide +kernel
def t126015 : CertTree := (.advance 5 7 t162408)
theorem t126015_ok : checkTreeNode 11 72 11 [1,9,6,0,8,4,7,0,2,3] [] [] t126015 = true := by
  dsimp only [t126015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162408_ok]
  decide +kernel
def t126014 : CertTree := (.conflictDup 3 5 6 8)
theorem t126014_ok : checkTreeNode 11 72 11 [1,0,6,8,9,4,7,10,2,3] [] [] t126014 = true := by
  decide +kernel
def t126013 : CertTree := (.conflictDup 0 2 5 7)
theorem t126013_ok : checkTreeNode 11 72 11 [1,10,6,8,9,4,7,0,2,3] [] [] t126013 = true := by
  decide +kernel
def t126012 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126012_ok : checkTreeNode 11 72 11 [1,0,6,8,9,4,7,0,2,3] [10] [] t126012 = true := by
  decide +kernel
def t126011 : CertTree := (.advance 5 7 t162407)
theorem t126011_ok : checkTreeNode 11 72 11 [1,9,6,8,0,4,7,0,2,3] [] [] t126011 = true := by
  dsimp only [t126011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162407_ok]
  decide +kernel
def t126010 : CertTree := (.conflictDup 0 3 7 10)
theorem t126010_ok : checkTreeNode 11 72 11 [1,8,6,0,0,4,7,10,2,3] [] [] t126010 = true := by
  decide +kernel
def t126009 : CertTree := (.conflictDup 1 3 4 6)
theorem t126009_ok : checkTreeNode 11 72 11 [1,8,6,0,10,4,7,0,2,3] [] [] t126009 = true := by
  decide +kernel
def t126008 : CertTree := (.advance 5 7 t162406)
theorem t126008_ok : checkTreeNode 11 72 11 [1,8,6,10,0,4,7,0,2,3] [] [] t126008 = true := by
  dsimp only [t126008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162406_ok]
  decide +kernel
def t126007 : CertTree := (.dual 2 [(1,p 0x25081a2108)] [])
theorem t126007_ok : checkTreeNode 11 72 11 [1,8,6,0,0,4,7,0,2,3] [10] [] t126007 = true := by
  decide +kernel
def t126006 : CertTree := (.advance 4 6 t162405)
theorem t126006_ok : checkTreeNode 11 72 11 [1,0,6,9,7,4,0,8,2,3] [] [] t126006 = true := by
  dsimp only [t126006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162405_ok]
  decide +kernel
def t126005 : CertTree := (.conflictDup 2 4 7 10)
theorem t126005_ok : checkTreeNode 11 72 11 [1,0,6,9,7,4,8,10,2,3] [] [] t126005 = true := by
  decide +kernel
def t126004 : CertTree := (.conflictDup 0 2 4 6)
theorem t126004_ok : checkTreeNode 11 72 11 [1,10,6,9,7,4,8,0,2,3] [] [] t126004 = true := by
  decide +kernel
def t126003 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t126003_ok : checkTreeNode 11 72 11 [1,0,6,9,7,4,8,0,2,3] [10] [] t126003 = true := by
  decide +kernel
def t126002 : CertTree := (.advance 4 6 t162404)
theorem t126002_ok : checkTreeNode 11 72 11 [1,9,6,0,7,4,8,0,2,3] [] [] t126002 = true := by
  dsimp only [t126002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162404_ok]
  decide +kernel
def t126001 : CertTree := (.conflictDup 3 5 7 10)
theorem t126001_ok : checkTreeNode 11 72 11 [1,0,6,8,7,4,9,10,2,3] [] [] t126001 = true := by
  decide +kernel
def t126000 : CertTree := (.conflictDup 0 2 4 6)
theorem t126000_ok : checkTreeNode 11 72 11 [1,10,6,8,7,4,9,0,2,3] [] [] t126000 = true := by
  decide +kernel
def t125999 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125999_ok : checkTreeNode 11 72 11 [1,0,6,8,7,4,9,0,2,3] [10] [] t125999 = true := by
  decide +kernel
def t125998 : CertTree := (.conflictDup 0 3 7 10)
theorem t125998_ok : checkTreeNode 11 72 11 [1,8,6,0,7,4,0,10,2,3] [] [] t125998 = true := by
  decide +kernel
def t125997 : CertTree := (.conflictDup 1 3 5 7)
theorem t125997_ok : checkTreeNode 11 72 11 [1,8,6,0,7,4,10,0,2,3] [] [] t125997 = true := by
  decide +kernel
def t125996 : CertTree := (.advance 4 6 t162403)
theorem t125996_ok : checkTreeNode 11 72 11 [1,8,6,10,7,4,0,0,2,3] [] [] t125996 = true := by
  dsimp only [t125996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162403_ok]
  decide +kernel
def t125995 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t125995_ok : checkTreeNode 11 72 11 [1,8,6,0,7,4,0,0,2,3] [10] [] t125995 = true := by
  decide +kernel
def t125994 : CertTree := (.conflictDup 4 6 7 10)
theorem t125994_ok : checkTreeNode 11 72 11 [1,0,6,7,10,4,8,9,2,3] [] [] t125994 = true := by
  decide +kernel
def t125993 : CertTree := (.conflictDup 0 2 7 9)
theorem t125993_ok : checkTreeNode 11 72 11 [1,10,6,7,0,4,8,9,2,3] [] [] t125993 = true := by
  decide +kernel
def t125992 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125992_ok : checkTreeNode 11 72 11 [1,0,6,7,0,4,8,9,2,3] [10] [] t125992 = true := by
  decide +kernel
def t125991 : CertTree := (.branch false t162400 [(4,t162401),(7,t162402)])
theorem t125991_ok : checkTreeNode 11 72 11 [1,9,6,7,0,4,8,0,2,3] [] [] t125991 = true := by
  dsimp only [t125991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162400_ok,t162401_ok,t162402_ok]
  decide +kernel
def t125990 : CertTree := (.conflictDup 5 7 7 10)
theorem t125990_ok : checkTreeNode 11 72 11 [1,0,6,7,8,4,10,9,2,3] [] [] t125990 = true := by
  decide +kernel
def t125989 : CertTree := (.conflictDup 0 2 7 9)
theorem t125989_ok : checkTreeNode 11 72 11 [1,10,6,7,8,4,0,9,2,3] [] [] t125989 = true := by
  decide +kernel
def t125988 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t125988_ok : checkTreeNode 11 72 11 [1,0,6,7,8,4,0,9,2,3] [10] [] t125988 = true := by
  decide +kernel
def t125987 : CertTree := (.conflictDup 0 3 7 10)
theorem t125987_ok : checkTreeNode 11 72 11 [1,8,6,7,0,4,0,10,2,3] [] [] t125987 = true := by
  decide +kernel
def t125986 : CertTree := (.conflictDup 1 3 5 7)
theorem t125986_ok : checkTreeNode 11 72 11 [1,8,6,7,0,4,10,0,2,3] [] [] t125986 = true := by
  decide +kernel
def t125985 : CertTree := (.conflictDup 1 3 4 6)
theorem t125985_ok : checkTreeNode 11 72 11 [1,8,6,7,10,4,0,0,2,3] [] [] t125985 = true := by
  decide +kernel
def t125984 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t125984_ok : checkTreeNode 11 72 11 [1,8,6,7,0,4,0,0,2,3] [10] [] t125984 = true := by
  decide +kernel
def t125983 : CertTree := (.conflictDup 2 4 7 10)
theorem t125983_ok : checkTreeNode 11 72 11 [1,7,6,9,0,4,0,10,2,3] [] [] t125983 = true := by
  decide +kernel
def t125982 : CertTree := (.conflictDup 0 3 5 7)
theorem t125982_ok : checkTreeNode 11 72 11 [1,7,6,9,0,4,10,0,2,3] [] [] t125982 = true := by
  decide +kernel
def t125981 : CertTree := (.conflictDup 0 3 4 6)
theorem t125981_ok : checkTreeNode 11 72 11 [1,7,6,9,10,4,0,0,2,3] [] [] t125981 = true := by
  decide +kernel
def t125980 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t125980_ok : checkTreeNode 11 72 11 [1,7,6,9,0,4,0,0,2,3] [10] [] t125980 = true := by
  decide +kernel
def t87022 : CertTree := (.branch false t126073 [(1,t126074),(4,t126075),(6,t126076)])
theorem t87022_ok : checkTreeNode 11 72 10 [1,0,8,6,0,4,0,7,2,3] [] [] t87022 = true := by
  dsimp only [t87022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126073_ok,t126074_ok,t126075_ok,t126076_ok]
  decide +kernel
def t87021 : CertTree := (.conflictDup 3 5 7 10)
theorem t87021_ok : checkTreeNode 11 72 10 [1,0,0,6,8,4,7,9,2,3] [] [] t87021 = true := by
  decide +kernel
def t87020 : CertTree := (.branch false t126070 [(1,t126071),(7,t126072)])
theorem t87020_ok : checkTreeNode 11 72 10 [1,0,9,6,8,4,7,0,2,3] [] [] t87020 = true := by
  dsimp only [t87020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126070_ok,t126071_ok,t126072_ok]
  decide +kernel
def t87019 : CertTree := (.advance 0 2 t126069)
theorem t87019_ok : checkTreeNode 11 72 10 [1,9,0,6,8,4,7,0,2,3] [] [] t87019 = true := by
  dsimp only [t87019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126069_ok]
  decide +kernel
def t87018 : CertTree := (.dual 28 [(1,p 0x2a520e290614828941079e3882),(1,p 0x2a520e290614828941079a3082)] [])
theorem t87018_ok : checkTreeNode 11 72 10 [1,0,0,6,8,4,7,0,2,3] [9] [] t87018 = true := by
  decide +kernel
def t87017 : CertTree := (.conflictDup 2 4 7 10)
theorem t87017_ok : checkTreeNode 11 72 10 [1,0,8,6,0,4,7,9,2,3] [] [] t87017 = true := by
  decide +kernel
def t87016 : CertTree := (.branch false t126066 [(1,t126067),(7,t126068)])
theorem t87016_ok : checkTreeNode 11 72 10 [1,0,8,6,9,4,7,0,2,3] [] [] t87016 = true := by
  dsimp only [t87016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126066_ok,t126067_ok,t126068_ok]
  decide +kernel
def t87015 : CertTree := (.advance 0 2 t126065)
theorem t87015_ok : checkTreeNode 11 72 10 [1,9,8,6,0,4,7,0,2,3] [] [] t87015 = true := by
  dsimp only [t87015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126065_ok]
  decide +kernel
def t87014 : CertTree := (.dual 10000 [(909,p 0x2a520e29061e394818a3122082),(682,p 0x4a1018a50e1882),(454,p 0x421018a50a1082),(455,p 0x14a50a1082)] [])
theorem t87014_ok : checkTreeNode 11 72 10 [1,0,8,6,0,4,7,0,2,3] [9] [] t87014 = true := by
  decide +kernel
def t87013 : CertTree := (.branch false t126061 [(2,t126062),(4,t126063),(7,t126064)])
theorem t87013_ok : checkTreeNode 11 72 10 [1,8,0,6,0,4,7,0,2,3] [] [] t87013 = true := by
  dsimp only [t87013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126061_ok,t126062_ok,t126063_ok,t126064_ok]
  decide +kernel
def t87012 : CertTree := (.conflictDup 4 6 7 9)
theorem t87012_ok : checkTreeNode 11 72 10 [1,0,0,6,7,4,8,9,2,3] [] [] t87012 = true := by
  decide +kernel
def t87011 : CertTree := (.branch false t126058 [(1,t126059),(7,t126060)])
theorem t87011_ok : checkTreeNode 11 72 10 [1,0,9,6,7,4,8,0,2,3] [] [] t87011 = true := by
  dsimp only [t87011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126058_ok,t126059_ok,t126060_ok]
  decide +kernel
def t87010 : CertTree := (.advance 0 2 t126057)
theorem t87010_ok : checkTreeNode 11 72 10 [1,9,0,6,7,4,8,0,2,3] [] [] t87010 = true := by
  dsimp only [t87010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126057_ok]
  decide +kernel
def t87009 : CertTree := (.dual 28 [(1,p 0x2a520e290614828941079e3882),(1,p 0x2a520e290614828941079a3082)] [])
theorem t87009_ok : checkTreeNode 11 72 10 [1,0,0,6,7,4,8,0,2,3] [9] [] t87009 = true := by
  decide +kernel
def t87008 : CertTree := (.conflictDup 2 4 7 10)
theorem t87008_ok : checkTreeNode 11 72 10 [1,0,8,6,7,4,0,9,2,3] [] [] t87008 = true := by
  decide +kernel
def t87007 : CertTree := (.conflictDup 3 5 5 7)
theorem t87007_ok : checkTreeNode 11 72 10 [1,0,8,6,7,4,9,0,2,3] [] [] t87007 = true := by
  decide +kernel
def t87006 : CertTree := (.conflictDup 1 3 3 6)
theorem t87006_ok : checkTreeNode 11 72 10 [1,9,8,6,7,4,0,0,2,3] [] [] t87006 = true := by
  decide +kernel
def t87005 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t87005_ok : checkTreeNode 11 72 10 [1,0,8,6,7,4,0,0,2,3] [9] [] t87005 = true := by
  decide +kernel
def t87004 : CertTree := (.branch false t126053 [(2,t126054),(6,t126055),(7,t126056)])
theorem t87004_ok : checkTreeNode 11 72 10 [1,8,0,6,7,4,0,0,2,3] [] [] t87004 = true := by
  dsimp only [t87004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126053_ok,t126054_ok,t126055_ok,t126056_ok]
  decide +kernel
def t87003 : CertTree := (.branch false t126050 [(1,t126051),(4,t126052)])
theorem t87003_ok : checkTreeNode 11 72 10 [1,0,7,6,0,4,8,9,2,3] [] [] t87003 = true := by
  dsimp only [t87003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126050_ok,t126051_ok,t126052_ok]
  decide +kernel
def t87002 : CertTree := (.conflictDup 2 4 4 6)
theorem t87002_ok : checkTreeNode 11 72 10 [1,0,7,6,9,4,8,0,2,3] [] [] t87002 = true := by
  decide +kernel
def t87001 : CertTree := (.advance 0 2 t126049)
theorem t87001_ok : checkTreeNode 11 72 10 [1,9,7,6,0,4,8,0,2,3] [] [] t87001 = true := by
  dsimp only [t87001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126049_ok]
  decide +kernel
def t87000 : CertTree := (.dual 10000 [(909,p 0x2a520e29061e394818a3122082),(682,p 0x4a1018a50e1882),(454,p 0x421018a50a1082),(455,p 0x14a50a1082)] [])
theorem t87000_ok : checkTreeNode 11 72 10 [1,0,7,6,0,4,8,0,2,3] [9] [] t87000 = true := by
  decide +kernel
def t86999 : CertTree := (.conflictDup 3 5 7 10)
theorem t86999_ok : checkTreeNode 11 72 10 [1,0,7,6,8,4,0,9,2,3] [] [] t86999 = true := by
  decide +kernel
def t86998 : CertTree := (.conflictDup 2 4 5 7)
theorem t86998_ok : checkTreeNode 11 72 10 [1,0,7,6,8,4,9,0,2,3] [] [] t86998 = true := by
  decide +kernel
def t86997 : CertTree := (.advance 0 2 t126048)
theorem t86997_ok : checkTreeNode 11 72 10 [1,9,7,6,8,4,0,0,2,3] [] [] t86997 = true := by
  dsimp only [t86997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126048_ok]
  decide +kernel
def t86996 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86996_ok : checkTreeNode 11 72 10 [1,0,7,6,8,4,0,0,2,3] [9] [] t86996 = true := by
  decide +kernel
def t86995 : CertTree := (.branch false t126044 [(4,t126045),(6,t126046),(7,t126047)])
theorem t86995_ok : checkTreeNode 11 72 10 [1,8,7,6,0,4,0,0,2,3] [] [] t86995 = true := by
  dsimp only [t86995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126044_ok,t126045_ok,t126046_ok,t126047_ok]
  decide +kernel
def t86994 : CertTree := (.branch false t126040 [(2,t126041),(4,t126042),(6,t126043)])
theorem t86994_ok : checkTreeNode 11 72 10 [1,7,0,6,0,4,0,9,2,3] [] [] t86994 = true := by
  dsimp only [t86994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126040_ok,t126041_ok,t126042_ok,t126043_ok]
  decide +kernel
def t86993 : CertTree := (.branch false t126036 [(2,t126037),(4,t126038),(7,t126039)])
theorem t86993_ok : checkTreeNode 11 72 10 [1,7,0,6,0,4,9,0,2,3] [] [] t86993 = true := by
  dsimp only [t86993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126036_ok,t126037_ok,t126038_ok,t126039_ok]
  decide +kernel
def t86992 : CertTree := (.branch false t126032 [(2,t126033),(6,t126034),(7,t126035)])
theorem t86992_ok : checkTreeNode 11 72 10 [1,7,0,6,9,4,0,0,2,3] [] [] t86992 = true := by
  dsimp only [t86992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126032_ok,t126033_ok,t126034_ok,t126035_ok]
  decide +kernel
def t86991 : CertTree := (.branch false t126028 [(4,t126029),(6,t126030),(7,t126031)])
theorem t86991_ok : checkTreeNode 11 72 10 [1,7,9,6,0,4,0,0,2,3] [] [] t86991 = true := by
  dsimp only [t86991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126028_ok,t126029_ok,t126030_ok,t126031_ok]
  decide +kernel
def t86990 : CertTree := (.branch false t126023 [(2,t126024),(4,t126025),(6,t126026),(7,t126027)])
theorem t86990_ok : checkTreeNode 11 72 10 [1,7,0,6,0,4,0,0,2,3] [9] [] t86990 = true := by
  dsimp only [t86990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126023_ok,t126024_ok,t126025_ok,t126026_ok,t126027_ok]
  decide +kernel
def t86989 : CertTree := (.branch false t126019 [(1,t126020),(4,t126021),(6,t126022)])
theorem t86989_ok : checkTreeNode 11 72 10 [1,0,6,8,0,4,0,7,2,3] [] [] t86989 = true := by
  dsimp only [t86989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126019_ok,t126020_ok,t126021_ok,t126022_ok]
  decide +kernel
def t86988 : CertTree := (.conflictDup 5 7 7 9)
theorem t86988_ok : checkTreeNode 11 72 10 [1,0,6,0,8,4,7,9,2,3] [] [] t86988 = true := by
  decide +kernel
def t86987 : CertTree := (.branch false t126016 [(1,t126017),(7,t126018)])
theorem t86987_ok : checkTreeNode 11 72 10 [1,0,6,9,8,4,7,0,2,3] [] [] t86987 = true := by
  dsimp only [t86987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126016_ok,t126017_ok,t126018_ok]
  decide +kernel
def t86986 : CertTree := (.advance 0 2 t126015)
theorem t86986_ok : checkTreeNode 11 72 10 [1,9,6,0,8,4,7,0,2,3] [] [] t86986 = true := by
  dsimp only [t86986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126015_ok]
  decide +kernel
def t86985 : CertTree := (.dual 10000 [(769,p 0x2a520e290612828f1883122082),(385,p 0xa90838b10830e1882),(1923,p 0x10840a1082)] [])
theorem t86985_ok : checkTreeNode 11 72 10 [1,0,6,0,8,4,7,0,2,3] [9] [] t86985 = true := by
  decide +kernel
def t86984 : CertTree := (.conflictDup 2 4 7 10)
theorem t86984_ok : checkTreeNode 11 72 10 [1,0,6,8,0,4,7,9,2,3] [] [] t86984 = true := by
  decide +kernel
def t86983 : CertTree := (.branch false t126012 [(1,t126013),(7,t126014)])
theorem t86983_ok : checkTreeNode 11 72 10 [1,0,6,8,9,4,7,0,2,3] [] [] t86983 = true := by
  dsimp only [t86983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126012_ok,t126013_ok,t126014_ok]
  decide +kernel
def t86982 : CertTree := (.advance 0 2 t126011)
theorem t86982_ok : checkTreeNode 11 72 10 [1,9,6,8,0,4,7,0,2,3] [] [] t86982 = true := by
  dsimp only [t86982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126011_ok]
  decide +kernel
def t86981 : CertTree := (.dual 10000 [(909,p 0x2a520e29061e394818a3122082),(682,p 0x4a1018a50e1882),(454,p 0x421018a50a1082),(455,p 0x14a50a1082)] [])
theorem t86981_ok : checkTreeNode 11 72 10 [1,0,6,8,0,4,7,0,2,3] [9] [] t86981 = true := by
  decide +kernel
def t86980 : CertTree := (.branch false t126007 [(3,t126008),(4,t126009),(7,t126010)])
theorem t86980_ok : checkTreeNode 11 72 10 [1,8,6,0,0,4,7,0,2,3] [] [] t86980 = true := by
  dsimp only [t86980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126007_ok,t126008_ok,t126009_ok,t126010_ok]
  decide +kernel
def t86979 : CertTree := (.conflictDup 5 7 7 10)
theorem t86979_ok : checkTreeNode 11 72 10 [1,0,6,0,7,4,9,8,2,3] [] [] t86979 = true := by
  decide +kernel
def t86978 : CertTree := (.advance 7 9 t126006)
theorem t86978_ok : checkTreeNode 11 72 10 [1,0,6,9,7,4,0,8,2,3] [] [] t86978 = true := by
  dsimp only [t86978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126006_ok]
  decide +kernel
def t86977 : CertTree := (.conflictDup 0 2 7 9)
theorem t86977_ok : checkTreeNode 11 72 10 [1,9,6,0,7,4,0,8,2,3] [] [] t86977 = true := by
  decide +kernel
def t86976 : CertTree := (.dual 9998 [(714,p 0x1528e610728f1883162882),(2143,p 0x39ce10840a1082)] [])
theorem t86976_ok : checkTreeNode 11 72 10 [1,0,6,0,7,4,0,8,2,3] [9] [] t86976 = true := by
  decide +kernel
def t86975 : CertTree := (.conflictDup 4 6 7 9)
theorem t86975_ok : checkTreeNode 11 72 10 [1,0,6,0,7,4,8,9,2,3] [] [] t86975 = true := by
  decide +kernel
def t86974 : CertTree := (.branch false t126003 [(1,t126004),(7,t126005)])
theorem t86974_ok : checkTreeNode 11 72 10 [1,0,6,9,7,4,8,0,2,3] [] [] t86974 = true := by
  dsimp only [t86974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126003_ok,t126004_ok,t126005_ok]
  decide +kernel
def t86973 : CertTree := (.advance 0 2 t126002)
theorem t86973_ok : checkTreeNode 11 72 10 [1,9,6,0,7,4,8,0,2,3] [] [] t86973 = true := by
  dsimp only [t86973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126002_ok]
  decide +kernel
def t86972 : CertTree := (.dual 10000 [(769,p 0x2a520e290612828f1883122082),(385,p 0xa90838b10830e1882),(1923,p 0x10840a1082)] [])
theorem t86972_ok : checkTreeNode 11 72 10 [1,0,6,0,7,4,8,0,2,3] [9] [] t86972 = true := by
  decide +kernel
def t86971 : CertTree := (.conflictDup 2 4 7 10)
theorem t86971_ok : checkTreeNode 11 72 10 [1,0,6,8,7,4,0,9,2,3] [] [] t86971 = true := by
  decide +kernel
def t86970 : CertTree := (.branch false t125999 [(1,t126000),(7,t126001)])
theorem t86970_ok : checkTreeNode 11 72 10 [1,0,6,8,7,4,9,0,2,3] [] [] t86970 = true := by
  dsimp only [t86970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125999_ok,t126000_ok,t126001_ok]
  decide +kernel
def t86969 : CertTree := (.conflictDup 1 3 3 5)
theorem t86969_ok : checkTreeNode 11 72 10 [1,9,6,8,7,4,0,0,2,3] [] [] t86969 = true := by
  decide +kernel
def t86968 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86968_ok : checkTreeNode 11 72 10 [1,0,6,8,7,4,0,0,2,3] [9] [] t86968 = true := by
  decide +kernel
def t86967 : CertTree := (.branch false t125995 [(3,t125996),(6,t125997),(7,t125998)])
theorem t86967_ok : checkTreeNode 11 72 10 [1,8,6,0,7,4,0,0,2,3] [] [] t86967 = true := by
  dsimp only [t86967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125995_ok,t125996_ok,t125997_ok,t125998_ok]
  decide +kernel
def t86966 : CertTree := (.branch false t125992 [(1,t125993),(4,t125994)])
theorem t86966_ok : checkTreeNode 11 72 10 [1,0,6,7,0,4,8,9,2,3] [] [] t86966 = true := by
  dsimp only [t86966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125992_ok,t125993_ok,t125994_ok]
  decide +kernel
def t86965 : CertTree := (.conflictDup 2 4 4 6)
theorem t86965_ok : checkTreeNode 11 72 10 [1,0,6,7,9,4,8,0,2,3] [] [] t86965 = true := by
  decide +kernel
def t86964 : CertTree := (.advance 0 2 t125991)
theorem t86964_ok : checkTreeNode 11 72 10 [1,9,6,7,0,4,8,0,2,3] [] [] t86964 = true := by
  dsimp only [t86964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125991_ok]
  decide +kernel
def t86963 : CertTree := (.dual 10000 [(909,p 0x2a520e29061e394818a3122082),(682,p 0x4a1018a50e1882),(454,p 0x421018a50a1082),(455,p 0x14a50a1082)] [])
theorem t86963_ok : checkTreeNode 11 72 10 [1,0,6,7,0,4,8,0,2,3] [9] [] t86963 = true := by
  decide +kernel
def t86962 : CertTree := (.branch false t125988 [(1,t125989),(6,t125990)])
theorem t86962_ok : checkTreeNode 11 72 10 [1,0,6,7,8,4,0,9,2,3] [] [] t86962 = true := by
  dsimp only [t86962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125988_ok,t125989_ok,t125990_ok]
  decide +kernel
def t86961 : CertTree := (.conflictDup 2 4 5 7)
theorem t86961_ok : checkTreeNode 11 72 10 [1,0,6,7,8,4,9,0,2,3] [] [] t86961 = true := by
  decide +kernel
def t86960 : CertTree := (.conflictDup 1 3 3 5)
theorem t86960_ok : checkTreeNode 11 72 10 [1,9,6,7,8,4,0,0,2,3] [] [] t86960 = true := by
  decide +kernel
def t86959 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86959_ok : checkTreeNode 11 72 10 [1,0,6,7,8,4,0,0,2,3] [9] [] t86959 = true := by
  decide +kernel
def t86958 : CertTree := (.branch false t125984 [(4,t125985),(6,t125986),(7,t125987)])
theorem t86958_ok : checkTreeNode 11 72 10 [1,8,6,7,0,4,0,0,2,3] [] [] t86958 = true := by
  dsimp only [t86958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125984_ok,t125985_ok,t125986_ok,t125987_ok]
  decide +kernel
def t86957 : CertTree := (.conflictDup 0 3 7 10)
theorem t86957_ok : checkTreeNode 11 72 10 [1,7,6,0,0,4,0,9,2,3] [] [] t86957 = true := by
  decide +kernel
def t86956 : CertTree := (.conflictDup 1 3 5 7)
theorem t86956_ok : checkTreeNode 11 72 10 [1,7,6,0,0,4,9,0,2,3] [] [] t86956 = true := by
  decide +kernel
def t86955 : CertTree := (.conflictDup 1 3 4 6)
theorem t86955_ok : checkTreeNode 11 72 10 [1,7,6,0,9,4,0,0,2,3] [] [] t86955 = true := by
  decide +kernel
def t86954 : CertTree := (.branch false t125980 [(4,t125981),(6,t125982),(7,t125983)])
theorem t86954_ok : checkTreeNode 11 72 10 [1,7,6,9,0,4,0,0,2,3] [] [] t86954 = true := by
  dsimp only [t86954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125980_ok,t125981_ok,t125982_ok,t125983_ok]
  decide +kernel
def t86953 : CertTree := (.dual 10000 [(3333,p 0x153c73986922106),(3334,p 0x1ce7162108)] [])
theorem t86953_ok : checkTreeNode 11 72 10 [1,7,6,0,0,4,0,0,2,3] [9] [] t86953 = true := by
  decide +kernel
def t52256 : CertTree := (.conflictDup 5 7 7 10)
theorem t52256_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,8,7,2,3] [] [] t52256 = true := by
  decide +kernel
def t52255 : CertTree := (.conflictDup 4 6 7 10)
theorem t52255_ok : checkTreeNode 11 72 9 [1,0,0,6,8,4,0,7,2,3] [] [] t52255 = true := by
  decide +kernel
def t52254 : CertTree := (.advance 7 9 t87022)
theorem t52254_ok : checkTreeNode 11 72 9 [1,0,8,6,0,4,0,7,2,3] [] [] t52254 = true := by
  dsimp only [t52254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87022_ok]
  decide +kernel
def t52253 : CertTree := (.conflictDup 0 2 7 9)
theorem t52253_ok : checkTreeNode 11 72 9 [1,8,0,6,0,4,0,7,2,3] [] [] t52253 = true := by
  decide +kernel
def t52252 : CertTree := (.dual 8 [(1,p 0x2a41cc3c62905922082),(1,p 0xe738629438a1082)] [])
theorem t52252_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,0,7,2,3] [8] [] t52252 = true := by
  decide +kernel
def t52251 : CertTree := (.dual 10000 [(909,p 0x3c62905922082),(909,p 0x3c629048e1882),(455,p 0xa1082)] [])
theorem t52251_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,7,8,2,3] [] [] t52251 = true := by
  decide +kernel
def t52250 : CertTree := (.branch false t87018 [(1,t87019),(2,t87020),(7,t87021)])
theorem t52250_ok : checkTreeNode 11 72 9 [1,0,0,6,8,4,7,0,2,3] [] [] t52250 = true := by
  dsimp only [t52250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87018_ok,t87019_ok,t87020_ok,t87021_ok]
  decide +kernel
def t52249 : CertTree := (.branch false t87014 [(1,t87015),(4,t87016),(7,t87017)])
theorem t52249_ok : checkTreeNode 11 72 9 [1,0,8,6,0,4,7,0,2,3] [] [] t52249 = true := by
  dsimp only [t52249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87014_ok,t87015_ok,t87016_ok,t87017_ok]
  decide +kernel
def t52248 : CertTree := (.advance 0 2 t87013)
theorem t52248_ok : checkTreeNode 11 72 9 [1,8,0,6,0,4,7,0,2,3] [] [] t52248 = true := by
  dsimp only [t52248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87013_ok]
  decide +kernel
def t52247 : CertTree := (.dual 10001 [(159,p 0x54a41c520c3c729079e3882),(952,p 0x54a41c520c3c72906922082),(1111,p 0xa1082)] [])
theorem t52247_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,7,0,2,3] [8] [] t52247 = true := by
  decide +kernel
def t52246 : CertTree := (.conflictDup 3 5 7 10)
theorem t52246_ok : checkTreeNode 11 72 9 [1,0,0,6,7,4,0,8,2,3] [] [] t52246 = true := by
  decide +kernel
def t52245 : CertTree := (.branch false t87009 [(1,t87010),(2,t87011),(7,t87012)])
theorem t52245_ok : checkTreeNode 11 72 9 [1,0,0,6,7,4,8,0,2,3] [] [] t52245 = true := by
  dsimp only [t52245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87009_ok,t87010_ok,t87011_ok,t87012_ok]
  decide +kernel
def t52244 : CertTree := (.branch false t87005 [(1,t87006),(6,t87007),(7,t87008)])
theorem t52244_ok : checkTreeNode 11 72 9 [1,0,8,6,7,4,0,0,2,3] [] [] t52244 = true := by
  dsimp only [t52244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87005_ok,t87006_ok,t87007_ok,t87008_ok]
  decide +kernel
def t52243 : CertTree := (.advance 0 2 t87004)
theorem t52243_ok : checkTreeNode 11 72 9 [1,8,0,6,7,4,0,0,2,3] [] [] t52243 = true := by
  dsimp only [t52243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87004_ok]
  decide +kernel
def t52242 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t52242_ok : checkTreeNode 11 72 9 [1,0,0,6,7,4,0,0,2,3] [8] [] t52242 = true := by
  decide +kernel
def t52241 : CertTree := (.conflictDup 2 4 7 10)
theorem t52241_ok : checkTreeNode 11 72 9 [1,0,7,6,0,4,0,8,2,3] [] [] t52241 = true := by
  decide +kernel
def t52240 : CertTree := (.branch false t87000 [(1,t87001),(4,t87002),(7,t87003)])
theorem t52240_ok : checkTreeNode 11 72 9 [1,0,7,6,0,4,8,0,2,3] [] [] t52240 = true := by
  dsimp only [t52240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87000_ok,t87001_ok,t87002_ok,t87003_ok]
  decide +kernel
def t52239 : CertTree := (.branch false t86996 [(1,t86997),(6,t86998),(7,t86999)])
theorem t52239_ok : checkTreeNode 11 72 9 [1,0,7,6,8,4,0,0,2,3] [] [] t52239 = true := by
  dsimp only [t52239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86996_ok,t86997_ok,t86998_ok,t86999_ok]
  decide +kernel
def t52238 : CertTree := (.advance 0 2 t86995)
theorem t52238_ok : checkTreeNode 11 72 9 [1,8,7,6,0,4,0,0,2,3] [] [] t52238 = true := by
  dsimp only [t52238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86995_ok]
  decide +kernel
def t52237 : CertTree := (.dual 10003 [(53,p 0x55524e61e39481ca31a3082),(263,p 0x55520e61e314818a3122082),(947,p 0x55520e61e314814a3122082),(53,p 0x55320e61e314814a3122082),(263,p 0x54f1ce61a314814a3122082),(158,p 0x39ce14a50a1082)] [])
theorem t52237_ok : checkTreeNode 11 72 9 [1,0,7,6,0,4,0,0,2,3] [8] [] t52237 = true := by
  decide +kernel
def t52236 : CertTree := (.branch false t86990 [(2,t86991),(4,t86992),(6,t86993),(7,t86994)])
theorem t52236_ok : checkTreeNode 11 72 9 [1,7,0,6,0,4,0,0,2,3] [] [] t52236 = true := by
  dsimp only [t52236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86990_ok,t86991_ok,t86992_ok,t86993_ok,t86994_ok]
  decide +kernel
def t52235 : CertTree := (.conflictDup 5 7 7 10)
theorem t52235_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,8,7,2,3] [] [] t52235 = true := by
  decide +kernel
def t52234 : CertTree := (.conflictDup 4 6 7 10)
theorem t52234_ok : checkTreeNode 11 72 9 [1,0,6,0,8,4,0,7,2,3] [] [] t52234 = true := by
  decide +kernel
def t52233 : CertTree := (.advance 7 9 t86989)
theorem t52233_ok : checkTreeNode 11 72 9 [1,0,6,8,0,4,0,7,2,3] [] [] t52233 = true := by
  dsimp only [t52233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86989_ok]
  decide +kernel
def t52232 : CertTree := (.conflictDup 0 2 7 9)
theorem t52232_ok : checkTreeNode 11 72 9 [1,8,6,0,0,4,0,7,2,3] [] [] t52232 = true := by
  decide +kernel
def t52231 : CertTree := (.dual 8 [(1,p 0x2a41cc34b10830e1882),(2,p 0xe738b10840a1082),(3,p 0x162108)] [])
theorem t52231_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,0,7,2,3] [8] [] t52231 = true := by
  decide +kernel
def t52230 : CertTree := (.dual 10 [(1,p 0x3cd1483122082),(1,p 0x3cb10830e1882)] [])
theorem t52230_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,7,8,2,3] [] [] t52230 = true := by
  decide +kernel
def t52229 : CertTree := (.branch false t86985 [(1,t86986),(3,t86987),(7,t86988)])
theorem t52229_ok : checkTreeNode 11 72 9 [1,0,6,0,8,4,7,0,2,3] [] [] t52229 = true := by
  dsimp only [t52229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86985_ok,t86986_ok,t86987_ok,t86988_ok]
  decide +kernel
def t52228 : CertTree := (.branch false t86981 [(1,t86982),(4,t86983),(7,t86984)])
theorem t52228_ok : checkTreeNode 11 72 9 [1,0,6,8,0,4,7,0,2,3] [] [] t52228 = true := by
  dsimp only [t52228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86981_ok,t86982_ok,t86983_ok,t86984_ok]
  decide +kernel
def t52227 : CertTree := (.advance 0 2 t86980)
theorem t52227_ok : checkTreeNode 11 72 9 [1,8,6,0,0,4,7,0,2,3] [] [] t52227 = true := by
  dsimp only [t52227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86980_ok]
  decide +kernel
def t52226 : CertTree := (.dual 5000 [(347,p 0x54a41c520c44f1883122082),(139,p 0x54a41c520c3cd1483122082),(139,p 0x12840d10840e1882),(764,p 0xb10840a1082)] [])
theorem t52226_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,7,0,2,3] [8] [] t52226 = true := by
  decide +kernel
def t52225 : CertTree := (.branch false t86976 [(1,t86977),(3,t86978),(6,t86979)])
theorem t52225_ok : checkTreeNode 11 72 9 [1,0,6,0,7,4,0,8,2,3] [] [] t52225 = true := by
  dsimp only [t52225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86976_ok,t86977_ok,t86978_ok,t86979_ok]
  decide +kernel
def t52224 : CertTree := (.branch false t86972 [(1,t86973),(3,t86974),(7,t86975)])
theorem t52224_ok : checkTreeNode 11 72 9 [1,0,6,0,7,4,8,0,2,3] [] [] t52224 = true := by
  dsimp only [t52224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86972_ok,t86973_ok,t86974_ok,t86975_ok]
  decide +kernel
def t52223 : CertTree := (.branch false t86968 [(1,t86969),(6,t86970),(7,t86971)])
theorem t52223_ok : checkTreeNode 11 72 9 [1,0,6,8,7,4,0,0,2,3] [] [] t52223 = true := by
  dsimp only [t52223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86968_ok,t86969_ok,t86970_ok,t86971_ok]
  decide +kernel
def t52222 : CertTree := (.advance 0 2 t86967)
theorem t52222_ok : checkTreeNode 11 72 9 [1,8,6,0,7,4,0,0,2,3] [] [] t52222 = true := by
  dsimp only [t52222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86967_ok]
  decide +kernel
def t52221 : CertTree := (.dual 10000 [(714,p 0x55524e60e728d1883122082),(1429,p 0x54f1ce60e728b10830e1882)] [])
theorem t52221_ok : checkTreeNode 11 72 9 [1,0,6,0,7,4,0,0,2,3] [8] [] t52221 = true := by
  decide +kernel
def t52220 : CertTree := (.conflictDup 2 4 7 10)
theorem t52220_ok : checkTreeNode 11 72 9 [1,0,6,7,0,4,0,8,2,3] [] [] t52220 = true := by
  decide +kernel
def t52219 : CertTree := (.branch false t86963 [(1,t86964),(4,t86965),(7,t86966)])
theorem t52219_ok : checkTreeNode 11 72 9 [1,0,6,7,0,4,8,0,2,3] [] [] t52219 = true := by
  dsimp only [t52219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86963_ok,t86964_ok,t86965_ok,t86966_ok]
  decide +kernel
def t52218 : CertTree := (.branch false t86959 [(1,t86960),(6,t86961),(7,t86962)])
theorem t52218_ok : checkTreeNode 11 72 9 [1,0,6,7,8,4,0,0,2,3] [] [] t52218 = true := by
  dsimp only [t52218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86959_ok,t86960_ok,t86961_ok,t86962_ok]
  decide +kernel
def t52217 : CertTree := (.advance 0 2 t86958)
theorem t52217_ok : checkTreeNode 11 72 9 [1,8,6,7,0,4,0,0,2,3] [] [] t52217 = true := by
  dsimp only [t52217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86958_ok]
  decide +kernel
def t52216 : CertTree := (.dual 10003 [(53,p 0x55524e61e39481ca31a3082),(263,p 0x55520e61e314818a3122082),(947,p 0x55520e61e314814a3122082),(53,p 0x55320e61e314814a3122082),(263,p 0x54f1ce61a314814a3122082),(158,p 0x39ce14a50a1082)] [])
theorem t52216_ok : checkTreeNode 11 72 9 [1,0,6,7,0,4,0,0,2,3] [8] [] t52216 = true := by
  decide +kernel
def t52215 : CertTree := (.branch false t86953 [(3,t86954),(4,t86955),(6,t86956),(7,t86957)])
theorem t52215_ok : checkTreeNode 11 72 9 [1,7,6,0,0,4,0,0,2,3] [] [] t52215 = true := by
  dsimp only [t52215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86953_ok,t86954_ok,t86955_ok,t86956_ok,t86957_ok]
  decide +kernel
def t26784 : CertTree := (.branch false t52252 [(1,t52253),(2,t52254),(4,t52255),(6,t52256)])
theorem t26784_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,0,7,2,3] [] [] t26784 = true := by
  dsimp only [t26784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52252_ok,t52253_ok,t52254_ok,t52255_ok,t52256_ok]
  decide +kernel
def t26783 : CertTree := (.branch false t52247 [(1,t52248),(2,t52249),(4,t52250),(7,t52251)])
theorem t26783_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,7,0,2,3] [] [] t26783 = true := by
  dsimp only [t26783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52247_ok,t52248_ok,t52249_ok,t52250_ok,t52251_ok]
  decide +kernel
def t26782 : CertTree := (.branch false t52242 [(1,t52243),(2,t52244),(6,t52245),(7,t52246)])
theorem t26782_ok : checkTreeNode 11 72 8 [1,0,0,6,7,4,0,0,2,3] [] [] t26782 = true := by
  dsimp only [t26782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52242_ok,t52243_ok,t52244_ok,t52245_ok,t52246_ok]
  decide +kernel
def t26781 : CertTree := (.branch false t52237 [(1,t52238),(4,t52239),(6,t52240),(7,t52241)])
theorem t26781_ok : checkTreeNode 11 72 8 [1,0,7,6,0,4,0,0,2,3] [] [] t26781 = true := by
  dsimp only [t26781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52237_ok,t52238_ok,t52239_ok,t52240_ok,t52241_ok]
  decide +kernel
def t26780 : CertTree := (.advance 0 2 t52236)
theorem t26780_ok : checkTreeNode 11 72 8 [1,7,0,6,0,4,0,0,2,3] [] [] t26780 = true := by
  dsimp only [t26780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52236_ok]
  decide +kernel
def t26779 : CertTree := (.dual 10000 [(833,p 0xaaa51cc3c72906922082),(834,p 0xa9e39cc34629048e1882)] [])
theorem t26779_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,0,0,2,3] [7] [] t26779 = true := by
  decide +kernel
def t26778 : CertTree := (.branch false t52231 [(1,t52232),(3,t52233),(4,t52234),(6,t52235)])
theorem t26778_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,0,7,2,3] [] [] t26778 = true := by
  dsimp only [t26778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52231_ok,t52232_ok,t52233_ok,t52234_ok,t52235_ok]
  decide +kernel
def t26777 : CertTree := (.branch false t52226 [(1,t52227),(3,t52228),(4,t52229),(7,t52230)])
theorem t26777_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,7,0,2,3] [] [] t26777 = true := by
  dsimp only [t26777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52226_ok,t52227_ok,t52228_ok,t52229_ok,t52230_ok]
  decide +kernel
def t26776 : CertTree := (.branch false t52221 [(1,t52222),(3,t52223),(6,t52224),(7,t52225)])
theorem t26776_ok : checkTreeNode 11 72 8 [1,0,6,0,7,4,0,0,2,3] [] [] t26776 = true := by
  dsimp only [t26776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52221_ok,t52222_ok,t52223_ok,t52224_ok,t52225_ok]
  decide +kernel
def t26775 : CertTree := (.branch false t52216 [(1,t52217),(4,t52218),(6,t52219),(7,t52220)])
theorem t26775_ok : checkTreeNode 11 72 8 [1,0,6,7,0,4,0,0,2,3] [] [] t26775 = true := by
  dsimp only [t26775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52216_ok,t52217_ok,t52218_ok,t52219_ok,t52220_ok]
  decide +kernel
def t26774 : CertTree := (.advance 0 2 t52215)
theorem t26774_ok : checkTreeNode 11 72 8 [1,7,6,0,0,4,0,0,2,3] [] [] t26774 = true := by
  dsimp only [t26774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52215_ok]
  decide +kernel
def t26773 : CertTree := (.dual 10 [(1,p 0xaaa49cc3cd1883122082),(1,p 0x99e39cc34910830e1882)] [])
theorem t26773_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,0,0,2,3] [7] [] t26773 = true := by
  decide +kernel
def t11039 : CertTree := (.branch false t26779 [(1,t26780),(2,t26781),(4,t26782),(6,t26783),(7,t26784)])
theorem t11039_ok : checkTreeNode 11 72 7 [1,0,0,6,0,4,0,0,2,3] [] [] t11039 = true := by
  dsimp only [t11039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26779_ok,t26780_ok,t26781_ok,t26782_ok,t26783_ok,t26784_ok]
  decide +kernel
def t11038 : CertTree := (.branch false t26773 [(1,t26774),(3,t26775),(4,t26776),(6,t26777),(7,t26778)])
theorem t11038_ok : checkTreeNode 11 72 7 [1,0,6,0,0,4,0,0,2,3] [] [] t11038 = true := by
  dsimp only [t11038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26773_ok,t26774_ok,t26775_ok,t26776_ok,t26777_ok,t26778_ok]
  decide +kernel
end Pure11L72
