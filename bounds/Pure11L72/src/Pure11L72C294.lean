import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228142 : CertTree := (.conflictDup 1 3 7 10)
theorem t228142_ok : checkTreeNode 11 72 16 [3,2,15,1,9,14,8,4,7,6] [] [] t228142 = true := by
  decide +kernel
def t228141 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228141_ok : checkTreeNode 11 72 16 [3,2,0,1,9,14,8,4,7,6] [15] [] t228141 = true := by
  decide +kernel
def t228140 : CertTree := (.conflictDup 1 4 7 10)
theorem t228140_ok : checkTreeNode 11 72 16 [3,2,15,1,9,13,7,4,8,6] [] [] t228140 = true := by
  decide +kernel
def t228139 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228139_ok : checkTreeNode 11 72 16 [3,2,0,1,9,13,7,4,8,6] [15] [] t228139 = true := by
  decide +kernel
def t225135 : CertTree := (.branch false t228141 [(2,t228142)])
theorem t225135_ok : checkTreeNode 11 72 15 [3,2,0,1,9,14,8,4,7,6] [] [] t225135 = true := by
  dsimp only [t225135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228141_ok,t228142_ok]
  decide +kernel
def t225134 : CertTree := (.conflictDup 1 4 7 10)
theorem t225134_ok : checkTreeNode 11 72 15 [3,2,14,1,9,0,8,4,7,6] [] [] t225134 = true := by
  decide +kernel
def t225133 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225133_ok : checkTreeNode 11 72 15 [3,2,0,1,9,0,8,4,7,6] [14] [] t225133 = true := by
  decide +kernel
def t225132 : CertTree := (.conflictDup 1 4 7 10)
theorem t225132_ok : checkTreeNode 11 72 15 [3,2,14,1,8,10,12,4,7,6] [] [] t225132 = true := by
  decide +kernel
def t225131 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225131_ok : checkTreeNode 11 72 15 [3,2,0,1,8,10,12,4,7,6] [14] [] t225131 = true := by
  decide +kernel
def t225130 : CertTree := (.branch false t228139 [(2,t228140)])
theorem t225130_ok : checkTreeNode 11 72 15 [3,2,0,1,9,13,7,4,8,6] [] [] t225130 = true := by
  dsimp only [t225130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228139_ok,t228140_ok]
  decide +kernel
def t225129 : CertTree := (.conflictDup 1 4 7 10)
theorem t225129_ok : checkTreeNode 11 72 15 [3,2,14,1,8,11,12,4,6,7] [] [] t225129 = true := by
  decide +kernel
def t225128 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225128_ok : checkTreeNode 11 72 15 [3,2,0,1,8,11,12,4,6,7] [14] [] t225128 = true := by
  decide +kernel
def t218603 : CertTree := (.branch false t225133 [(2,t225134),(5,t225135)])
theorem t218603_ok : checkTreeNode 11 72 14 [3,2,0,1,9,0,8,4,7,6] [] [] t218603 = true := by
  dsimp only [t218603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225133_ok,t225134_ok,t225135_ok]
  decide +kernel
def t218602 : CertTree := (.branch false t225131 [(2,t225132)])
theorem t218602_ok : checkTreeNode 11 72 14 [3,2,0,1,8,10,12,4,7,6] [] [] t218602 = true := by
  dsimp only [t218602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225131_ok,t225132_ok]
  decide +kernel
def t218601 : CertTree := (.advance 8 10 t225130)
theorem t218601_ok : checkTreeNode 11 72 14 [3,2,0,1,9,13,7,4,8,6] [] [] t218601 = true := by
  dsimp only [t218601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225130_ok]
  decide +kernel
def t218600 : CertTree := (.conflictDup 2 4 8 10)
theorem t218600_ok : checkTreeNode 11 72 14 [3,2,13,1,9,0,7,4,8,6] [] [] t218600 = true := by
  decide +kernel
def t218599 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218599_ok : checkTreeNode 11 72 14 [3,2,0,1,9,0,7,4,8,6] [13] [] t218599 = true := by
  decide +kernel
def t218598 : CertTree := (.branch false t225128 [(2,t225129)])
theorem t218598_ok : checkTreeNode 11 72 14 [3,2,0,1,8,11,12,4,6,7] [] [] t218598 = true := by
  dsimp only [t218598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225128_ok,t225129_ok]
  decide +kernel
def t204507 : CertTree := (.advance 8 10 t218603)
theorem t204507_ok : checkTreeNode 11 72 13 [3,2,0,1,9,0,8,4,7,6] [] [] t204507 = true := by
  dsimp only [t204507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218603_ok]
  decide +kernel
def t204506 : CertTree := (.conflictDup 3 6 6 9)
theorem t204506_ok : checkTreeNode 11 72 13 [3,2,0,1,8,12,10,4,7,6] [] [] t204506 = true := by
  decide +kernel
def t204505 : CertTree := (.conflictDup 2 4 8 10)
theorem t204505_ok : checkTreeNode 11 72 13 [3,2,12,1,8,0,10,4,7,6] [] [] t204505 = true := by
  decide +kernel
def t204504 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204504_ok : checkTreeNode 11 72 13 [3,2,0,1,8,0,10,4,7,6] [12] [] t204504 = true := by
  decide +kernel
def t204503 : CertTree := (.advance 8 10 t218602)
theorem t204503_ok : checkTreeNode 11 72 13 [3,2,0,1,8,10,12,4,7,6] [] [] t204503 = true := by
  dsimp only [t204503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218602_ok]
  decide +kernel
def t204502 : CertTree := (.conflictDup 2 4 8 10)
theorem t204502_ok : checkTreeNode 11 72 13 [3,2,12,1,8,10,0,4,7,6] [] [] t204502 = true := by
  decide +kernel
def t204501 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t204501_ok : checkTreeNode 11 72 13 [3,2,0,1,8,10,0,4,7,6] [12] [] t204501 = true := by
  decide +kernel
def t204500 : CertTree := (.branch false t218599 [(2,t218600),(5,t218601)])
theorem t204500_ok : checkTreeNode 11 72 13 [3,2,0,1,9,0,7,4,8,6] [] [] t204500 = true := by
  dsimp only [t204500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218599_ok,t218600_ok,t218601_ok]
  decide +kernel
def t204499 : CertTree := (.conflictDup 3 6 6 9)
theorem t204499_ok : checkTreeNode 11 72 13 [3,2,0,1,8,12,11,4,6,7] [] [] t204499 = true := by
  decide +kernel
def t204498 : CertTree := (.conflictDup 2 4 8 10)
theorem t204498_ok : checkTreeNode 11 72 13 [3,2,12,1,8,0,11,4,6,7] [] [] t204498 = true := by
  decide +kernel
def t204497 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204497_ok : checkTreeNode 11 72 13 [3,2,0,1,8,0,11,4,6,7] [12] [] t204497 = true := by
  decide +kernel
def t204496 : CertTree := (.advance 8 10 t218598)
theorem t204496_ok : checkTreeNode 11 72 13 [3,2,0,1,8,11,12,4,6,7] [] [] t204496 = true := by
  dsimp only [t204496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218598_ok]
  decide +kernel
def t204495 : CertTree := (.conflictDup 2 4 8 10)
theorem t204495_ok : checkTreeNode 11 72 13 [3,2,12,1,8,11,0,4,6,7] [] [] t204495 = true := by
  decide +kernel
def t204494 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t204494_ok : checkTreeNode 11 72 13 [3,2,0,1,8,11,0,4,6,7] [12] [] t204494 = true := by
  decide +kernel
def t179116 : CertTree := (.advance 6 8 t204507)
theorem t179116_ok : checkTreeNode 11 72 12 [3,2,0,1,9,0,8,4,7,6] [] [] t179116 = true := by
  dsimp only [t179116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204507_ok]
  decide +kernel
def t179115 : CertTree := (.branch false t204504 [(2,t204505),(5,t204506)])
theorem t179115_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,10,4,7,6] [] [] t179115 = true := by
  dsimp only [t179115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204504_ok,t204505_ok,t204506_ok]
  decide +kernel
def t179114 : CertTree := (.branch false t204501 [(2,t204502),(6,t204503)])
theorem t179114_ok : checkTreeNode 11 72 12 [3,2,0,1,8,10,0,4,7,6] [] [] t179114 = true := by
  dsimp only [t179114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204501_ok,t204502_ok,t204503_ok]
  decide +kernel
def t179113 : CertTree := (.advance 7 9 t204500)
theorem t179113_ok : checkTreeNode 11 72 12 [3,2,0,1,9,0,7,4,8,6] [] [] t179113 = true := by
  dsimp only [t179113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204500_ok]
  decide +kernel
def t179112 : CertTree := (.conflictDup 5 7 7 10)
theorem t179112_ok : checkTreeNode 11 72 12 [3,2,0,1,9,7,11,4,8,6] [] [] t179112 = true := by
  decide +kernel
def t179111 : CertTree := (.conflictDup 1 4 8 10)
theorem t179111_ok : checkTreeNode 11 72 12 [3,2,11,1,9,7,0,4,8,6] [] [] t179111 = true := by
  decide +kernel
def t179110 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179110_ok : checkTreeNode 11 72 12 [3,2,0,1,9,7,0,4,8,6] [11] [] t179110 = true := by
  decide +kernel
def t179109 : CertTree := (.conflictDup 6 8 8 10)
theorem t179109_ok : checkTreeNode 11 72 12 [3,2,0,1,7,10,11,4,9,6] [] [] t179109 = true := by
  decide +kernel
def t179108 : CertTree := (.conflictDup 2 5 7 10)
theorem t179108_ok : checkTreeNode 11 72 12 [3,2,11,1,7,10,0,4,9,6] [] [] t179108 = true := by
  decide +kernel
def t179107 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179107_ok : checkTreeNode 11 72 12 [3,2,0,1,7,10,0,4,9,6] [11] [] t179107 = true := by
  decide +kernel
def t179106 : CertTree := (.branch false t204497 [(2,t204498),(5,t204499)])
theorem t179106_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,11,4,6,7] [] [] t179106 = true := by
  dsimp only [t179106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204497_ok,t204498_ok,t204499_ok]
  decide +kernel
def t179105 : CertTree := (.branch false t204494 [(2,t204495),(6,t204496)])
theorem t179105_ok : checkTreeNode 11 72 12 [3,2,0,1,8,11,0,4,6,7] [] [] t179105 = true := by
  dsimp only [t179105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204494_ok,t204495_ok,t204496_ok]
  decide +kernel
def t179104 : CertTree := (.conflictDup 1 3 8 10)
theorem t179104_ok : checkTreeNode 11 72 12 [3,2,11,1,8,0,0,4,6,7] [] [] t179104 = true := by
  decide +kernel
def t179103 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t179103_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,0,4,6,7] [11] [] t179103 = true := by
  decide +kernel
def t145303 : CertTree := (.advance 7 9 t179116)
theorem t145303_ok : checkTreeNode 11 72 11 [3,2,0,1,9,0,8,4,7,6] [] [] t145303 = true := by
  dsimp only [t145303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179116_ok]
  decide +kernel
def t145302 : CertTree := (.advance 7 9 t179115)
theorem t145302_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,10,4,7,6] [] [] t145302 = true := by
  dsimp only [t145302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179115_ok]
  decide +kernel
def t145301 : CertTree := (.advance 7 9 t179114)
theorem t145301_ok : checkTreeNode 11 72 11 [3,2,0,1,8,10,0,4,7,6] [] [] t145301 = true := by
  dsimp only [t145301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179114_ok]
  decide +kernel
def t145300 : CertTree := (.conflictDup 1 4 8 10)
theorem t145300_ok : checkTreeNode 11 72 11 [3,2,10,1,8,0,0,4,7,6] [] [] t145300 = true := by
  decide +kernel
def t145299 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t145299_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,0,4,7,6] [10] [] t145299 = true := by
  decide +kernel
def t145298 : CertTree := (.advance 6 8 t179113)
theorem t145298_ok : checkTreeNode 11 72 11 [3,2,0,1,9,0,7,4,8,6] [] [] t145298 = true := by
  dsimp only [t145298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179113_ok]
  decide +kernel
def t145297 : CertTree := (.conflictDup 3 6 7 10)
theorem t145297_ok : checkTreeNode 11 72 11 [3,2,0,1,10,7,9,4,8,6] [] [] t145297 = true := by
  decide +kernel
def t145296 : CertTree := (.conflictDup 1 3 7 9)
theorem t145296_ok : checkTreeNode 11 72 11 [3,2,10,1,0,7,9,4,8,6] [] [] t145296 = true := by
  decide +kernel
def t145295 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145295_ok : checkTreeNode 11 72 11 [3,2,0,1,0,7,9,4,8,6] [10] [] t145295 = true := by
  decide +kernel
def t145294 : CertTree := (.branch false t179110 [(2,t179111),(6,t179112)])
theorem t145294_ok : checkTreeNode 11 72 11 [3,2,0,1,9,7,0,4,8,6] [] [] t145294 = true := by
  dsimp only [t145294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179110_ok,t179111_ok,t179112_ok]
  decide +kernel
def t145293 : CertTree := (.dual 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] [])
theorem t145293_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,10,4,9,6] [] [] t145293 = true := by
  decide +kernel
def t145292 : CertTree := (.branch false t179107 [(2,t179108),(6,t179109)])
theorem t145292_ok : checkTreeNode 11 72 11 [3,2,0,1,7,10,0,4,9,6] [] [] t145292 = true := by
  dsimp only [t145292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179107_ok,t179108_ok,t179109_ok]
  decide +kernel
def t145291 : CertTree := (.conflictDup 0 3 8 10)
theorem t145291_ok : checkTreeNode 11 72 11 [3,2,10,1,7,0,0,4,9,6] [] [] t145291 = true := by
  decide +kernel
def t145290 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t145290_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,0,4,9,6] [10] [] t145290 = true := by
  decide +kernel
def t145289 : CertTree := (.branch false t179103 [(2,t179104),(5,t179105),(6,t179106)])
theorem t145289_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,0,4,6,7] [] [] t145289 = true := by
  dsimp only [t145289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179103_ok,t179104_ok,t179105_ok,t179106_ok]
  decide +kernel
def t106054 : CertTree := (.conflictDup 5 7 7 10)
theorem t106054_ok : checkTreeNode 11 72 10 [3,2,0,1,0,9,8,4,7,6] [] [] t106054 = true := by
  decide +kernel
def t106053 : CertTree := (.advance 3 5 t145303)
theorem t106053_ok : checkTreeNode 11 72 10 [3,2,0,1,9,0,8,4,7,6] [] [] t106053 = true := by
  dsimp only [t106053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145303_ok]
  decide +kernel
def t106052 : CertTree := (.conflictDup 1 3 7 9)
theorem t106052_ok : checkTreeNode 11 72 10 [3,2,9,1,0,0,8,4,7,6] [] [] t106052 = true := by
  decide +kernel
def t106051 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106051_ok : checkTreeNode 11 72 10 [3,2,0,1,0,0,8,4,7,6] [9] [] t106051 = true := by
  decide +kernel
def t106050 : CertTree := (.conflictDup 6 8 8 10)
theorem t106050_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,9,4,7,6] [] [] t106050 = true := by
  decide +kernel
def t106049 : CertTree := (.conflictDup 4 6 7 10)
theorem t106049_ok : checkTreeNode 11 72 10 [3,2,0,1,9,8,0,4,7,6] [] [] t106049 = true := by
  decide +kernel
def t106048 : CertTree := (.conflictDup 1 3 7 9)
theorem t106048_ok : checkTreeNode 11 72 10 [3,2,9,1,0,8,0,4,7,6] [] [] t106048 = true := by
  decide +kernel
def t106047 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106047_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,0,4,7,6] [9] [] t106047 = true := by
  decide +kernel
def t106046 : CertTree := (.branch false t145299 [(2,t145300),(5,t145301),(6,t145302)])
theorem t106046_ok : checkTreeNode 11 72 10 [3,2,0,1,8,0,0,4,7,6] [] [] t106046 = true := by
  dsimp only [t106046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145299_ok,t145300_ok,t145301_ok,t145302_ok]
  decide +kernel
def t106045 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t106045_ok : checkTreeNode 11 72 10 [3,2,0,1,0,9,7,4,8,6] [] [] t106045 = true := by
  decide +kernel
def t106044 : CertTree := (.advance 3 5 t145298)
theorem t106044_ok : checkTreeNode 11 72 10 [3,2,0,1,9,0,7,4,8,6] [] [] t106044 = true := by
  dsimp only [t106044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145298_ok]
  decide +kernel
def t106043 : CertTree := (.conflictDup 0 3 8 10)
theorem t106043_ok : checkTreeNode 11 72 10 [3,2,9,1,0,0,7,4,8,6] [] [] t106043 = true := by
  decide +kernel
def t106042 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106042_ok : checkTreeNode 11 72 10 [3,2,0,1,0,0,7,4,8,6] [9] [] t106042 = true := by
  decide +kernel
def t106041 : CertTree := (.branch false t145295 [(2,t145296),(4,t145297)])
theorem t106041_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,9,4,8,6] [] [] t106041 = true := by
  dsimp only [t106041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145295_ok,t145296_ok,t145297_ok]
  decide +kernel
def t106040 : CertTree := (.advance 3 5 t145294)
theorem t106040_ok : checkTreeNode 11 72 10 [3,2,0,1,9,7,0,4,8,6] [] [] t106040 = true := by
  dsimp only [t106040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145294_ok]
  decide +kernel
def t106039 : CertTree := (.conflictDup 0 3 8 10)
theorem t106039_ok : checkTreeNode 11 72 10 [3,2,9,1,0,7,0,4,8,6] [] [] t106039 = true := by
  decide +kernel
def t106038 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106038_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,0,4,8,6] [9] [] t106038 = true := by
  decide +kernel
def t106037 : CertTree := (.branch false t145290 [(2,t145291),(5,t145292),(6,t145293)])
theorem t106037_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,0,4,9,6] [] [] t106037 = true := by
  dsimp only [t106037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145290_ok,t145291_ok,t145292_ok,t145293_ok]
  decide +kernel
def t106036 : CertTree := (.dual 17 [(1,p 0x54a4a0524e44831441882c518828c2),(1,p 0x54a4a0524e44831439882c518820c2)] [])
theorem t106036_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,9,4,0,6] [] [] t106036 = true := by
  decide +kernel
def t106035 : CertTree := (.dual 10000 [(455,p 0x54a4a0a92730839441c834618830c2),(454,p 0x54a4a0a92730839441c834518828c2)] [])
theorem t106035_ok : checkTreeNode 11 72 10 [3,2,0,1,7,9,0,4,0,6] [] [] t106035 = true := by
  decide +kernel
def t106034 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t106034_ok : checkTreeNode 11 72 10 [3,2,9,1,7,0,0,4,0,6] [] [] t106034 = true := by
  decide +kernel
def t106033 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t106033_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,0,4,0,6] [9] [] t106033 = true := by
  decide +kernel
def t106032 : CertTree := (.conflictDup 6 8 8 10)
theorem t106032_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,9,4,6,7] [] [] t106032 = true := by
  decide +kernel
def t106031 : CertTree := (.conflictDup 4 6 7 10)
theorem t106031_ok : checkTreeNode 11 72 10 [3,2,0,1,9,8,0,4,6,7] [] [] t106031 = true := by
  decide +kernel
def t106030 : CertTree := (.conflictDup 2 4 7 9)
theorem t106030_ok : checkTreeNode 11 72 10 [3,2,9,1,0,8,0,4,6,7] [] [] t106030 = true := by
  decide +kernel
def t106029 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106029_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,0,4,6,7] [9] [] t106029 = true := by
  decide +kernel
def t106028 : CertTree := (.advance 7 9 t145289)
theorem t106028_ok : checkTreeNode 11 72 10 [3,2,0,1,8,0,0,4,6,7] [] [] t106028 = true := by
  dsimp only [t106028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145289_ok]
  decide +kernel
def t106027 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106027_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,9,4,6,8] [] [] t106027 = true := by
  decide +kernel
def t106026 : CertTree := (.conflictDup 3 5 7 9)
theorem t106026_ok : checkTreeNode 11 72 10 [3,2,0,1,9,7,0,4,6,8] [] [] t106026 = true := by
  decide +kernel
def t106025 : CertTree := (.conflictDup 0 3 8 10)
theorem t106025_ok : checkTreeNode 11 72 10 [3,2,9,1,0,7,0,4,6,8] [] [] t106025 = true := by
  decide +kernel
def t106024 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106024_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,0,4,6,8] [9] [] t106024 = true := by
  decide +kernel
def t106023 : CertTree := (.conflictDup 5 7 8 10)
theorem t106023_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,9,4,8,7] [] [] t106023 = true := by
  decide +kernel
def t106022 : CertTree := (.conflictDup 4 6 8 10)
theorem t106022_ok : checkTreeNode 11 72 10 [3,2,0,1,9,6,0,4,8,7] [] [] t106022 = true := by
  decide +kernel
def t106021 : CertTree := (.conflictDup 0 4 8 10)
theorem t106021_ok : checkTreeNode 11 72 10 [3,2,9,1,0,6,0,4,8,7] [] [] t106021 = true := by
  decide +kernel
def t106020 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106020_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,0,4,8,7] [9] [] t106020 = true := by
  decide +kernel
def t66889 : CertTree := (.branch false t106051 [(2,t106052),(4,t106053),(5,t106054)])
theorem t66889_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,8,4,7,6] [] [] t66889 = true := by
  dsimp only [t66889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106051_ok,t106052_ok,t106053_ok,t106054_ok]
  decide +kernel
def t66888 : CertTree := (.branch false t106047 [(2,t106048),(4,t106049),(6,t106050)])
theorem t66888_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,0,4,7,6] [] [] t66888 = true := by
  dsimp only [t66888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106047_ok,t106048_ok,t106049_ok,t106050_ok]
  decide +kernel
def t66887 : CertTree := (.advance 3 5 t106046)
theorem t66887_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,0,4,7,6] [] [] t66887 = true := by
  dsimp only [t66887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106046_ok]
  decide +kernel
def t66886 : CertTree := (.conflictDup 0 3 8 10)
theorem t66886_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,0,4,7,6] [] [] t66886 = true := by
  decide +kernel
def t66885 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t66885_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,0,4,7,6] [8] [] t66885 = true := by
  decide +kernel
def t66884 : CertTree := (.branch false t106042 [(2,t106043),(4,t106044),(5,t106045)])
theorem t66884_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,7,4,8,6] [] [] t66884 = true := by
  dsimp only [t66884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106042_ok,t106043_ok,t106044_ok,t106045_ok]
  decide +kernel
def t66883 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t66883_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,7,4,0,6] [] [] t66883 = true := by
  decide +kernel
def t66882 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t66882_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,7,4,0,6] [] [] t66882 = true := by
  decide +kernel
def t66881 : CertTree := (.conflictDup 1 4 6 8)
theorem t66881_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,7,4,0,6] [] [] t66881 = true := by
  decide +kernel
def t66880 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t66880_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,7,4,0,6] [8] [] t66880 = true := by
  decide +kernel
def t66879 : CertTree := (.branch false t106038 [(2,t106039),(4,t106040),(6,t106041)])
theorem t66879_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,0,4,8,6] [] [] t66879 = true := by
  dsimp only [t66879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106038_ok,t106039_ok,t106040_ok,t106041_ok]
  decide +kernel
def t66878 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t66878_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,8,4,0,6] [] [] t66878 = true := by
  decide +kernel
def t66877 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730839441c834618830c2),(4167,p 0x4a52)] [])
theorem t66877_ok : checkTreeNode 11 72 9 [3,2,0,1,8,7,0,4,0,6] [] [] t66877 = true := by
  decide +kernel
def t66876 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t66876_ok : checkTreeNode 11 72 9 [3,2,8,1,0,7,0,4,0,6] [] [] t66876 = true := by
  decide +kernel
def t66875 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66875_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,0,4,0,6] [8] [] t66875 = true := by
  decide +kernel
def t66874 : CertTree := (.branch false t106033 [(2,t106034),(5,t106035),(6,t106036),(8,t106037)])
theorem t66874_ok : checkTreeNode 11 72 9 [3,2,0,1,7,0,0,4,0,6] [] [] t66874 = true := by
  dsimp only [t66874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106033_ok,t106034_ok,t106035_ok,t106036_ok,t106037_ok]
  decide +kernel
def t66873 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x6962948)] [])
theorem t66873_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,8,4,6,7] [] [] t66873 = true := by
  decide +kernel
def t66872 : CertTree := (.branch false t106029 [(2,t106030),(4,t106031),(6,t106032)])
theorem t66872_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,0,4,6,7] [] [] t66872 = true := by
  dsimp only [t66872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106029_ok,t106030_ok,t106031_ok,t106032_ok]
  decide +kernel
def t66871 : CertTree := (.advance 3 5 t106028)
theorem t66871_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,0,4,6,7] [] [] t66871 = true := by
  dsimp only [t66871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106028_ok]
  decide +kernel
def t66870 : CertTree := (.conflictDup 0 3 8 10)
theorem t66870_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,0,4,6,7] [] [] t66870 = true := by
  decide +kernel
def t66869 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t66869_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,0,4,6,7] [8] [] t66869 = true := by
  decide +kernel
def t66868 : CertTree := (.branch false t106024 [(2,t106025),(4,t106026),(6,t106027)])
theorem t66868_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,0,4,6,8] [] [] t66868 = true := by
  dsimp only [t66868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106024_ok,t106025_ok,t106026_ok,t106027_ok]
  decide +kernel
def t66867 : CertTree := (.dual 10004 [(78,p 0xa94a48a520528e294626494834618828c2),(310,p 0x54a524529029471e31482c418820c2),(930,p 0x54a524529029471a31482c418820c2),(232,p 0x54a524529034629020c6),(698,p 0x2a52922948162948),(1861,p 0x5294)] [])
theorem t66867_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,8,4,6,0] [] [] t66867 = true := by
  decide +kernel
def t66866 : CertTree := (.dual 10002 [(370,p 0xa94a48a520a92730839441c834618830c2),(618,p 0xa94a48a520a90730739439c82c518828c2),(987,p 0x54a52439ce),(62,p 0x2a5292),(1296,p 0x5294)] [])
theorem t66866_ok : checkTreeNode 11 72 9 [3,2,0,1,8,7,0,4,6,0] [] [] t66866 = true := by
  decide +kernel
def t66865 : CertTree := (.conflictDup 1 3 7 9)
theorem t66865_ok : checkTreeNode 11 72 9 [3,2,8,1,0,7,0,4,6,0] [] [] t66865 = true := by
  decide +kernel
def t66864 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t66864_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,0,4,6,0] [8] [] t66864 = true := by
  decide +kernel
def t66863 : CertTree := (.branch false t106020 [(2,t106021),(4,t106022),(6,t106023)])
theorem t66863_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,0,4,8,7] [] [] t66863 = true := by
  dsimp only [t66863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106020_ok,t106021_ok,t106022_ok,t106023_ok]
  decide +kernel
def t66862 : CertTree := (.dual 10002 [(294,p 0x54a4a0524e292622414834518828c2),(882,p 0x54a4a0524e25261e394824418820c2),(295,p 0x2a525025271a314824418820c2)] [])
theorem t66862_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,8,4,0,7] [] [] t66862 = true := by
  decide +kernel
def t66861 : CertTree := (.dual 9999 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0xa4a439ce),(2500,p 0x4a52)] [])
theorem t66861_ok : checkTreeNode 11 72 9 [3,2,0,1,8,6,0,4,0,7] [] [] t66861 = true := by
  decide +kernel
def t66860 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t66860_ok : checkTreeNode 11 72 9 [3,2,8,1,0,6,0,4,0,7] [] [] t66860 = true := by
  decide +kernel
def t66859 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66859_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,0,4,0,7] [8] [] t66859 = true := by
  decide +kernel
def t35475 : CertTree := (.branch false t66885 [(2,t66886),(4,t66887),(5,t66888),(6,t66889)])
theorem t35475_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,0,4,7,6] [] [] t35475 = true := by
  dsimp only [t35475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66885_ok,t66886_ok,t66887_ok,t66888_ok,t66889_ok]
  decide +kernel
def t35474 : CertTree := (.branch false t66880 [(2,t66881),(4,t66882),(5,t66883),(8,t66884)])
theorem t35474_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,7,4,0,6] [] [] t35474 = true := by
  dsimp only [t35474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66880_ok,t66881_ok,t66882_ok,t66883_ok,t66884_ok]
  decide +kernel
def t35473 : CertTree := (.branch false t66875 [(2,t66876),(4,t66877),(6,t66878),(8,t66879)])
theorem t35473_ok : checkTreeNode 11 72 8 [3,2,0,1,0,7,0,4,0,6] [] [] t35473 = true := by
  dsimp only [t35473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66875_ok,t66876_ok,t66877_ok,t66878_ok,t66879_ok]
  decide +kernel
def t35472 : CertTree := (.advance 3 5 t66874)
theorem t35472_ok : checkTreeNode 11 72 8 [3,2,0,1,7,0,0,4,0,6] [] [] t35472 = true := by
  dsimp only [t35472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66874_ok]
  decide +kernel
def t35471 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t35471_ok : checkTreeNode 11 72 8 [3,2,7,1,0,0,0,4,0,6] [] [] t35471 = true := by
  decide +kernel
def t35470 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t35470_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,0,4,0,6] [7] [] t35470 = true := by
  decide +kernel
def t35469 : CertTree := (.branch false t66869 [(2,t66870),(4,t66871),(5,t66872),(6,t66873)])
theorem t35469_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,0,4,6,7] [] [] t35469 = true := by
  dsimp only [t35469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66869_ok,t66870_ok,t66871_ok,t66872_ok,t66873_ok]
  decide +kernel
def t35468 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c89a314824418820c2),(1666,p 0x54a5246962948)] [])
theorem t35468_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,7,4,6,0] [] [] t35468 = true := by
  decide +kernel
def t35467 : CertTree := (.branch false t66864 [(2,t66865),(4,t66866),(6,t66867),(9,t66868)])
theorem t35467_ok : checkTreeNode 11 72 8 [3,2,0,1,0,7,0,4,6,0] [] [] t35467 = true := by
  dsimp only [t35467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66864_ok,t66865_ok,t66866_ok,t66867_ok,t66868_ok]
  decide +kernel
def t35466 : CertTree := (.dual 10000 [(435,p 0x15294914a4154c731439882c518828c2),(869,p 0x15294914a4133c631431882c418820c2),(2609,p 0x1529491e318c),(435,p 0xa528318c)] [])
theorem t35466_ok : checkTreeNode 11 72 8 [3,2,0,1,7,0,0,4,6,0] [] [] t35466 = true := by
  decide +kernel
def t35465 : CertTree := (.conflictDup 1 4 7 9)
theorem t35465_ok : checkTreeNode 11 72 8 [3,2,7,1,0,0,0,4,6,0] [] [] t35465 = true := by
  decide +kernel
def t35464 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t35464_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,0,4,6,0] [7] [] t35464 = true := by
  decide +kernel
def t35463 : CertTree := (.branch false t66859 [(2,t66860),(4,t66861),(6,t66862),(8,t66863)])
theorem t35463_ok : checkTreeNode 11 72 8 [3,2,0,1,0,6,0,4,0,7] [] [] t35463 = true := by
  dsimp only [t35463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66859_ok,t66860_ok,t66861_ok,t66862_ok,t66863_ok]
  decide +kernel
def t35462 : CertTree := (.dual 50 [(1,p 0x15294914a41528e622414834618830c2),(1,p 0x15294914a41528e622414834518828c2),(1,p 0x15294914a41524e622414834518828c2),(3,p 0x15294914a41320e61a314824418820c2)] [])
theorem t35462_ok : checkTreeNode 11 72 8 [3,2,0,1,0,6,0,4,7,0] [] [] t35462 = true := by
  decide +kernel
def t35461 : CertTree := (.dual 9999 [(667,p 0x1554a4a0524e25261e39482c518820c2),(666,p 0xaaa525029271e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t35461_ok : checkTreeNode 11 72 8 [3,2,0,1,0,6,7,4,0,0] [] [] t35461 = true := by
  decide +kernel
def t35460 : CertTree := (.dual 10002 [(370,p 0x1554a4a0a92730839441c834618830c2),(618,p 0x1554a4a0a90730739439c82c518828c2),(308,p 0x155494a039ce),(679,p 0x54a4a439ce),(62,p 0x2a5252),(1296,p 0x2a4a52)] [])
theorem t35460_ok : checkTreeNode 11 72 8 [3,2,0,1,7,6,0,4,0,0] [] [] t35460 = true := by
  decide +kernel
def t35459 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t35459_ok : checkTreeNode 11 72 8 [3,2,7,1,0,6,0,4,0,0] [] [] t35459 = true := by
  decide +kernel
def t35458 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t35458_ok : checkTreeNode 11 72 8 [3,2,0,1,0,6,0,4,0,0] [7] [] t35458 = true := by
  decide +kernel
def t15968 : CertTree := (.branch false t35470 [(2,t35471),(4,t35472),(5,t35473),(6,t35474),(8,t35475)])
theorem t15968_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,0,4,0,6] [] [] t15968 = true := by
  dsimp only [t15968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35470_ok,t35471_ok,t35472_ok,t35473_ok,t35474_ok,t35475_ok]
  decide +kernel
def t15967 : CertTree := (.branch false t35464 [(2,t35465),(4,t35466),(5,t35467),(6,t35468),(9,t35469)])
theorem t15967_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,0,4,6,0] [] [] t15967 = true := by
  dsimp only [t15967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35464_ok,t35465_ok,t35466_ok,t35467_ok,t35468_ok,t35469_ok]
  decide +kernel
def t15966 : CertTree := (.dual 9999 [(667,p 0x2aa94940a49c99e39482c518820c2),(666,p 0x2aa94940a49c89e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t15966_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,6,4,0,0] [] [] t15966 = true := by
  decide +kernel
def t15965 : CertTree := (.branch false t35458 [(2,t35459),(4,t35460),(6,t35461),(8,t35462),(9,t35463)])
theorem t15965_ok : checkTreeNode 11 72 7 [3,2,0,1,0,6,0,4,0,0] [] [] t15965 = true := by
  dsimp only [t15965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35458_ok,t35459_ok,t35460_ok,t35461_ok,t35462_ok,t35463_ok]
  decide +kernel
def t15964 : CertTree := (.dual 10002 [(526,p 0x2aa9494154c8314418834618830c2),(527,p 0x2aa94941544731431882c418820c2),(3158,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t15964_ok : checkTreeNode 11 72 7 [3,2,0,1,6,0,0,4,0,0] [] [] t15964 = true := by
  decide +kernel
def t15963 : CertTree := (.dual 30 [(1,p 0x2aa9494155511ca40c51852882942),(2,p 0xaaa52505513c62902946),(2,p 0x55529281e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t15963_ok : checkTreeNode 11 72 7 [3,2,6,1,0,0,0,4,0,0] [] [] t15963 = true := by
  decide +kernel
def t15962 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t15962_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,0,4,0,0] [6] [] t15962 = true := by
  decide +kernel
def t5486 : CertTree := (.branch false t15962 [(2,t15963),(4,t15964),(5,t15965),(6,t15966),(8,t15967),(9,t15968)])
theorem t5486_ok : checkTreeNode 11 72 6 [3,2,0,1,0,0,0,4,0,0] [] [] t5486 = true := by
  dsimp only [t5486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15962_ok,t15963_ok,t15964_ok,t15965_ok,t15966_ok,t15967_ok,t15968_ok]
  decide +kernel
def t1463 : CertTree := (.advance 0 2 t5486)
theorem t1463_ok : checkTreeNode 11 72 5 [3,2,0,1,0,0,0,4,0,0] [] [] t1463 = true := by
  dsimp only [t1463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5486_ok]
  decide +kernel
end Pure11L72
