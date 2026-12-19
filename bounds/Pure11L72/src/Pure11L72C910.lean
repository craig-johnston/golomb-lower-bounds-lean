import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229726 : CertTree := (.conflictDup 1 4 6 9)
theorem t229726_ok : checkTreeNode 11 72 17 [2,3,6,16,1,13,10,7,8,4] [] [] t229726 = true := by
  decide +kernel
def t229725 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t229725_ok : checkTreeNode 11 72 17 [2,3,6,0,1,13,10,7,8,4] [16] [] t229725 = true := by
  decide +kernel
def t229724 : CertTree := (.conflictDup 2 4 7 10)
theorem t229724_ok : checkTreeNode 11 72 17 [2,3,6,16,1,12,7,8,10,4] [] [] t229724 = true := by
  decide +kernel
def t229723 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t229723_ok : checkTreeNode 11 72 17 [2,3,6,0,1,12,7,8,10,4] [16] [] t229723 = true := by
  decide +kernel
def t228274 : CertTree := (.branch false t229725 [(3,t229726)])
theorem t228274_ok : checkTreeNode 11 72 16 [2,3,6,0,1,13,10,7,8,4] [] [] t228274 = true := by
  dsimp only [t228274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229725_ok,t229726_ok]
  decide +kernel
def t228273 : CertTree := (.conflictDup 2 5 7 10)
theorem t228273_ok : checkTreeNode 11 72 16 [2,3,6,15,1,13,7,10,8,4] [] [] t228273 = true := by
  decide +kernel
def t228272 : CertTree := (.dual 10 [(1,p 0x68c41852082902)] [])
theorem t228272_ok : checkTreeNode 11 72 16 [2,3,6,0,1,13,7,10,8,4] [15] [] t228272 = true := by
  decide +kernel
def t228271 : CertTree := (.branch false t229723 [(3,t229724)])
theorem t228271_ok : checkTreeNode 11 72 16 [2,3,6,0,1,12,7,8,10,4] [] [] t228271 = true := by
  dsimp only [t228271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229723_ok,t229724_ok]
  decide +kernel
def t228270 : CertTree := (.conflictDup 2 5 6 10)
theorem t228270_ok : checkTreeNode 11 72 16 [2,3,15,13,1,8,12,7,4,6] [] [] t228270 = true := by
  decide +kernel
def t228269 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228269_ok : checkTreeNode 11 72 16 [2,3,0,13,1,8,12,7,4,6] [15] [] t228269 = true := by
  decide +kernel
def t228268 : CertTree := (.conflictDup 0 5 6 10)
theorem t228268_ok : checkTreeNode 11 72 16 [2,3,15,8,1,13,12,7,4,6] [] [] t228268 = true := by
  decide +kernel
def t228267 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228267_ok : checkTreeNode 11 72 16 [2,3,0,8,1,13,12,7,4,6] [15] [] t228267 = true := by
  decide +kernel
def t228266 : CertTree := (.conflictDup 3 6 7 10)
theorem t228266_ok : checkTreeNode 11 72 16 [2,3,9,15,1,7,11,13,4,6] [] [] t228266 = true := by
  decide +kernel
def t228265 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228265_ok : checkTreeNode 11 72 16 [2,3,9,0,1,7,11,13,4,6] [15] [] t228265 = true := by
  decide +kernel
def t225336 : CertTree := (.conflictDup 0 4 7 10)
theorem t225336_ok : checkTreeNode 11 72 15 [2,3,14,6,1,10,9,13,8,4] [] [] t225336 = true := by
  decide +kernel
def t225335 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225335_ok : checkTreeNode 11 72 15 [2,3,0,6,1,10,9,13,8,4] [14] [] t225335 = true := by
  decide +kernel
def t225334 : CertTree := (.advance 7 9 t228274)
theorem t225334_ok : checkTreeNode 11 72 15 [2,3,6,0,1,13,10,7,8,4] [] [] t225334 = true := by
  dsimp only [t225334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228274_ok]
  decide +kernel
def t225333 : CertTree := (.branch false t228272 [(3,t228273)])
theorem t225333_ok : checkTreeNode 11 72 15 [2,3,6,0,1,13,7,10,8,4] [] [] t225333 = true := by
  dsimp only [t225333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228272_ok,t228273_ok]
  decide +kernel
def t225332 : CertTree := (.advance 6 8 t228271)
theorem t225332_ok : checkTreeNode 11 72 15 [2,3,6,0,1,12,7,8,10,4] [] [] t225332 = true := by
  dsimp only [t225332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228271_ok]
  decide +kernel
def t225331 : CertTree := (.branch false t228269 [(2,t228270)])
theorem t225331_ok : checkTreeNode 11 72 15 [2,3,0,13,1,8,12,7,4,6] [] [] t225331 = true := by
  dsimp only [t225331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228269_ok,t228270_ok]
  decide +kernel
def t225330 : CertTree := (.conflictDup 3 6 6 9)
theorem t225330_ok : checkTreeNode 11 72 15 [2,3,13,14,1,8,12,7,4,6] [] [] t225330 = true := by
  decide +kernel
def t225329 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225329_ok : checkTreeNode 11 72 15 [2,3,13,0,1,8,12,7,4,6] [14] [] t225329 = true := by
  decide +kernel
def t225328 : CertTree := (.branch false t228267 [(2,t228268)])
theorem t225328_ok : checkTreeNode 11 72 15 [2,3,0,8,1,13,12,7,4,6] [] [] t225328 = true := by
  dsimp only [t225328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228267_ok,t228268_ok]
  decide +kernel
def t225327 : CertTree := (.conflictDup 3 6 6 9)
theorem t225327_ok : checkTreeNode 11 72 15 [2,3,13,8,1,14,12,7,4,6] [] [] t225327 = true := by
  decide +kernel
def t225326 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t225326_ok : checkTreeNode 11 72 15 [2,3,13,8,1,0,12,7,4,6] [14] [] t225326 = true := by
  decide +kernel
def t225325 : CertTree := (.branch false t228265 [(3,t228266)])
theorem t225325_ok : checkTreeNode 11 72 15 [2,3,9,0,1,7,11,13,4,6] [] [] t225325 = true := by
  dsimp only [t225325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228265_ok,t228266_ok]
  decide +kernel
def t225324 : CertTree := (.conflictDup 1 3 7 9)
theorem t225324_ok : checkTreeNode 11 72 15 [2,3,14,7,1,11,9,13,4,6] [] [] t225324 = true := by
  decide +kernel
def t225323 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225323_ok : checkTreeNode 11 72 15 [2,3,0,7,1,11,9,13,4,6] [14] [] t225323 = true := by
  decide +kernel
def t219240 : CertTree := (.branch false t225335 [(2,t225336)])
theorem t219240_ok : checkTreeNode 11 72 14 [2,3,0,6,1,10,9,13,8,4] [] [] t219240 = true := by
  dsimp only [t219240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225335_ok,t225336_ok]
  decide +kernel
def t219239 : CertTree := (.conflictDup 2 4 5 7)
theorem t219239_ok : checkTreeNode 11 72 14 [2,3,13,6,1,10,9,0,8,4] [] [] t219239 = true := by
  decide +kernel
def t219238 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t219238_ok : checkTreeNode 11 72 14 [2,3,0,6,1,10,9,0,8,4] [13] [] t219238 = true := by
  decide +kernel
def t219237 : CertTree := (.conflictDup 4 7 7 10)
theorem t219237_ok : checkTreeNode 11 72 14 [2,3,0,6,1,9,13,11,8,4] [] [] t219237 = true := by
  decide +kernel
def t219236 : CertTree := (.conflictDup 1 5 7 10)
theorem t219236_ok : checkTreeNode 11 72 14 [2,3,13,6,1,9,0,11,8,4] [] [] t219236 = true := by
  decide +kernel
def t219235 : CertTree := (.dual 1 [] [])
theorem t219235_ok : checkTreeNode 11 72 14 [2,3,0,6,1,9,0,11,8,4] [13] [] t219235 = true := by
  decide +kernel
def t219234 : CertTree := (.advance 4 6 t225334)
theorem t219234_ok : checkTreeNode 11 72 14 [2,3,6,0,1,13,10,7,8,4] [] [] t219234 = true := by
  dsimp only [t219234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225334_ok]
  decide +kernel
def t219233 : CertTree := (.conflictDup 2 4 7 10)
theorem t219233_ok : checkTreeNode 11 72 14 [2,3,6,13,1,0,10,7,8,4] [] [] t219233 = true := by
  decide +kernel
def t219232 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t219232_ok : checkTreeNode 11 72 14 [2,3,6,0,1,0,10,7,8,4] [13] [] t219232 = true := by
  decide +kernel
def t219231 : CertTree := (.advance 4 6 t225333)
theorem t219231_ok : checkTreeNode 11 72 14 [2,3,6,0,1,13,7,10,8,4] [] [] t219231 = true := by
  dsimp only [t219231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225333_ok]
  decide +kernel
def t219230 : CertTree := (.conflictDup 1 4 7 10)
theorem t219230_ok : checkTreeNode 11 72 14 [2,3,6,13,1,0,7,10,8,4] [] [] t219230 = true := by
  decide +kernel
def t219229 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t219229_ok : checkTreeNode 11 72 14 [2,3,6,0,1,0,7,10,8,4] [13] [] t219229 = true := by
  decide +kernel
def t219228 : CertTree := (.advance 8 10 t225332)
theorem t219228_ok : checkTreeNode 11 72 14 [2,3,6,0,1,12,7,8,10,4] [] [] t219228 = true := by
  dsimp only [t219228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225332_ok]
  decide +kernel
def t219227 : CertTree := (.advance 3 5 t225331)
theorem t219227_ok : checkTreeNode 11 72 14 [2,3,0,13,1,8,12,7,4,6] [] [] t219227 = true := by
  dsimp only [t219227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225331_ok]
  decide +kernel
def t219226 : CertTree := (.branch false t225329 [(3,t225330)])
theorem t219226_ok : checkTreeNode 11 72 14 [2,3,13,0,1,8,12,7,4,6] [] [] t219226 = true := by
  dsimp only [t219226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225329_ok,t225330_ok]
  decide +kernel
def t219225 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t219225_ok : checkTreeNode 11 72 14 [2,3,0,0,1,8,12,7,4,6] [13] [] t219225 = true := by
  decide +kernel
def t219224 : CertTree := (.advance 4 6 t225328)
theorem t219224_ok : checkTreeNode 11 72 14 [2,3,0,8,1,13,12,7,4,6] [] [] t219224 = true := by
  dsimp only [t219224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225328_ok]
  decide +kernel
def t219223 : CertTree := (.branch false t225326 [(5,t225327)])
theorem t219223_ok : checkTreeNode 11 72 14 [2,3,13,8,1,0,12,7,4,6] [] [] t219223 = true := by
  dsimp only [t219223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225326_ok,t225327_ok]
  decide +kernel
def t219222 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t219222_ok : checkTreeNode 11 72 14 [2,3,0,8,1,0,12,7,4,6] [13] [] t219222 = true := by
  decide +kernel
def t219221 : CertTree := (.conflictDup 3 6 6 8)
theorem t219221_ok : checkTreeNode 11 72 14 [2,3,0,11,1,8,7,13,4,6] [] [] t219221 = true := by
  decide +kernel
def t219220 : CertTree := (.conflictDup 1 3 4 7)
theorem t219220_ok : checkTreeNode 11 72 14 [2,3,13,11,1,8,7,0,4,6] [] [] t219220 = true := by
  decide +kernel
def t219219 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219219_ok : checkTreeNode 11 72 14 [2,3,0,11,1,8,7,0,4,6] [13] [] t219219 = true := by
  decide +kernel
def t219218 : CertTree := (.conflictDup 3 6 6 8)
theorem t219218_ok : checkTreeNode 11 72 14 [2,3,0,8,1,11,7,13,4,6] [] [] t219218 = true := by
  decide +kernel
def t219217 : CertTree := (.conflictDup 0 3 5 7)
theorem t219217_ok : checkTreeNode 11 72 14 [2,3,13,8,1,11,7,0,4,6] [] [] t219217 = true := by
  decide +kernel
def t219216 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219216_ok : checkTreeNode 11 72 14 [2,3,0,8,1,11,7,0,4,6] [13] [] t219216 = true := by
  decide +kernel
def t219215 : CertTree := (.conflictDup 4 7 7 9)
theorem t219215_ok : checkTreeNode 11 72 14 [2,3,0,11,1,7,9,13,4,6] [] [] t219215 = true := by
  decide +kernel
def t219214 : CertTree := (.conflictDup 1 3 5 7)
theorem t219214_ok : checkTreeNode 11 72 14 [2,3,13,11,1,7,9,0,4,6] [] [] t219214 = true := by
  decide +kernel
def t219213 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219213_ok : checkTreeNode 11 72 14 [2,3,0,11,1,7,9,0,4,6] [13] [] t219213 = true := by
  decide +kernel
def t219212 : CertTree := (.advance 0 3 t225325)
theorem t219212_ok : checkTreeNode 11 72 14 [2,3,9,0,1,7,11,13,4,6] [] [] t219212 = true := by
  dsimp only [t219212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225325_ok]
  decide +kernel
def t219211 : CertTree := (.conflictDup 0 3 3 5)
theorem t219211_ok : checkTreeNode 11 72 14 [2,3,9,13,1,7,11,0,4,6] [] [] t219211 = true := by
  decide +kernel
def t219210 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t219210_ok : checkTreeNode 11 72 14 [2,3,9,0,1,7,11,0,4,6] [13] [] t219210 = true := by
  decide +kernel
def t219209 : CertTree := (.branch false t225323 [(2,t225324)])
theorem t219209_ok : checkTreeNode 11 72 14 [2,3,0,7,1,11,9,13,4,6] [] [] t219209 = true := by
  dsimp only [t219209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225323_ok,t225324_ok]
  decide +kernel
def t219208 : CertTree := (.conflictDup 2 4 5 7)
theorem t219208_ok : checkTreeNode 11 72 14 [2,3,13,7,1,11,9,0,4,6] [] [] t219208 = true := by
  decide +kernel
def t219207 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t219207_ok : checkTreeNode 11 72 14 [2,3,0,7,1,11,9,0,4,6] [13] [] t219207 = true := by
  decide +kernel
def t205796 : CertTree := (.branch false t219238 [(2,t219239),(7,t219240)])
theorem t205796_ok : checkTreeNode 11 72 13 [2,3,0,6,1,10,9,0,8,4] [] [] t205796 = true := by
  dsimp only [t205796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219238_ok,t219239_ok,t219240_ok]
  decide +kernel
def t205795 : CertTree := (.branch false t219235 [(2,t219236),(6,t219237)])
theorem t205795_ok : checkTreeNode 11 72 13 [2,3,0,6,1,9,0,11,8,4] [] [] t205795 = true := by
  dsimp only [t205795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219235_ok,t219236_ok,t219237_ok]
  decide +kernel
def t205794 : CertTree := (.conflictDup 3 7 7 10)
theorem t205794_ok : checkTreeNode 11 72 13 [2,3,0,6,1,10,8,12,9,4] [] [] t205794 = true := by
  decide +kernel
def t205793 : CertTree := (.conflictDup 2 4 5 7)
theorem t205793_ok : checkTreeNode 11 72 13 [2,3,12,6,1,10,8,0,9,4] [] [] t205793 = true := by
  decide +kernel
def t205792 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205792_ok : checkTreeNode 11 72 13 [2,3,0,6,1,10,8,0,9,4] [12] [] t205792 = true := by
  decide +kernel
def t205791 : CertTree := (.branch false t219232 [(3,t219233),(5,t219234)])
theorem t205791_ok : checkTreeNode 11 72 13 [2,3,6,0,1,0,10,7,8,4] [] [] t205791 = true := by
  dsimp only [t205791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219232_ok,t219233_ok,t219234_ok]
  decide +kernel
def t205790 : CertTree := (.conflictDup 4 7 7 10)
theorem t205790_ok : checkTreeNode 11 72 13 [2,3,6,0,1,12,8,7,10,4] [] [] t205790 = true := by
  decide +kernel
def t205789 : CertTree := (.conflictDup 1 4 7 10)
theorem t205789_ok : checkTreeNode 11 72 13 [2,3,6,12,1,0,8,7,10,4] [] [] t205789 = true := by
  decide +kernel
def t205788 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205788_ok : checkTreeNode 11 72 13 [2,3,6,0,1,0,8,7,10,4] [12] [] t205788 = true := by
  decide +kernel
def t205787 : CertTree := (.branch false t219229 [(3,t219230),(5,t219231)])
theorem t205787_ok : checkTreeNode 11 72 13 [2,3,6,0,1,0,7,10,8,4] [] [] t205787 = true := by
  dsimp only [t205787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219229_ok,t219230_ok,t219231_ok]
  decide +kernel
def t205786 : CertTree := (.advance 4 6 t219228)
theorem t205786_ok : checkTreeNode 11 72 13 [2,3,6,0,1,12,7,8,10,4] [] [] t205786 = true := by
  dsimp only [t205786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219228_ok]
  decide +kernel
def t205785 : CertTree := (.conflictDup 1 5 7 10)
theorem t205785_ok : checkTreeNode 11 72 13 [2,3,6,12,1,0,7,8,10,4] [] [] t205785 = true := by
  decide +kernel
def t205784 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205784_ok : checkTreeNode 11 72 13 [2,3,6,0,1,0,7,8,10,4] [12] [] t205784 = true := by
  decide +kernel
def t205783 : CertTree := (.branch false t219225 [(2,t219226),(3,t219227)])
theorem t205783_ok : checkTreeNode 11 72 13 [2,3,0,0,1,8,12,7,4,6] [] [] t205783 = true := by
  dsimp only [t205783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219225_ok,t219226_ok,t219227_ok]
  decide +kernel
def t205782 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t205782_ok : checkTreeNode 11 72 13 [2,3,0,12,1,8,0,7,4,6] [] [] t205782 = true := by
  decide +kernel
def t205781 : CertTree := (.conflictDup 0 3 7 10)
theorem t205781_ok : checkTreeNode 11 72 13 [2,3,12,0,1,8,0,7,4,6] [] [] t205781 = true := by
  decide +kernel
def t205780 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t205780_ok : checkTreeNode 11 72 13 [2,3,0,0,1,8,0,7,4,6] [12] [] t205780 = true := by
  decide +kernel
def t205779 : CertTree := (.branch false t219222 [(2,t219223),(5,t219224)])
theorem t205779_ok : checkTreeNode 11 72 13 [2,3,0,8,1,0,12,7,4,6] [] [] t205779 = true := by
  dsimp only [t205779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219222_ok,t219223_ok,t219224_ok]
  decide +kernel
def t205778 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t205778_ok : checkTreeNode 11 72 13 [2,3,0,8,1,12,0,7,4,6] [] [] t205778 = true := by
  decide +kernel
def t205777 : CertTree := (.conflictDup 0 3 7 10)
theorem t205777_ok : checkTreeNode 11 72 13 [2,3,12,8,1,0,0,7,4,6] [] [] t205777 = true := by
  decide +kernel
def t205776 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t205776_ok : checkTreeNode 11 72 13 [2,3,0,8,1,0,0,7,4,6] [12] [] t205776 = true := by
  decide +kernel
def t205775 : CertTree := (.branch false t219219 [(2,t219220),(7,t219221)])
theorem t205775_ok : checkTreeNode 11 72 13 [2,3,0,11,1,8,7,0,4,6] [] [] t205775 = true := by
  dsimp only [t205775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219219_ok,t219220_ok,t219221_ok]
  decide +kernel
def t205774 : CertTree := (.conflictDup 3 6 7 10)
theorem t205774_ok : checkTreeNode 11 72 13 [2,3,0,8,1,12,7,11,4,6] [] [] t205774 = true := by
  decide +kernel
def t205773 : CertTree := (.conflictDup 2 5 7 10)
theorem t205773_ok : checkTreeNode 11 72 13 [2,3,12,8,1,0,7,11,4,6] [] [] t205773 = true := by
  decide +kernel
def t205772 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205772_ok : checkTreeNode 11 72 13 [2,3,0,8,1,0,7,11,4,6] [12] [] t205772 = true := by
  decide +kernel
def t205771 : CertTree := (.branch false t219216 [(2,t219217),(7,t219218)])
theorem t205771_ok : checkTreeNode 11 72 13 [2,3,0,8,1,11,7,0,4,6] [] [] t205771 = true := by
  dsimp only [t205771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219216_ok,t219217_ok,t219218_ok]
  decide +kernel
def t205770 : CertTree := (.conflictDup 5 7 7 10)
theorem t205770_ok : checkTreeNode 11 72 13 [2,3,11,0,1,7,12,9,4,6] [] [] t205770 = true := by
  decide +kernel
def t205769 : CertTree := (.conflictDup 3 5 7 9)
theorem t205769_ok : checkTreeNode 11 72 13 [2,3,11,12,1,7,0,9,4,6] [] [] t205769 = true := by
  decide +kernel
def t205768 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t205768_ok : checkTreeNode 11 72 13 [2,3,11,0,1,7,0,9,4,6] [12] [] t205768 = true := by
  decide +kernel
def t205767 : CertTree := (.conflictDup 3 6 6 8)
theorem t205767_ok : checkTreeNode 11 72 13 [2,3,0,12,1,7,9,11,4,6] [] [] t205767 = true := by
  decide +kernel
def t205766 : CertTree := (.conflictDup 1 3 7 9)
theorem t205766_ok : checkTreeNode 11 72 13 [2,3,12,0,1,7,9,11,4,6] [] [] t205766 = true := by
  decide +kernel
def t205765 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t205765_ok : checkTreeNode 11 72 13 [2,3,0,0,1,7,9,11,4,6] [12] [] t205765 = true := by
  decide +kernel
def t205764 : CertTree := (.branch false t219213 [(2,t219214),(7,t219215)])
theorem t205764_ok : checkTreeNode 11 72 13 [2,3,0,11,1,7,9,0,4,6] [] [] t205764 = true := by
  dsimp only [t205764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219213_ok,t219214_ok,t219215_ok]
  decide +kernel
def t205763 : CertTree := (.branch false t219210 [(3,t219211),(7,t219212)])
theorem t205763_ok : checkTreeNode 11 72 13 [2,3,9,0,1,7,11,0,4,6] [] [] t205763 = true := by
  dsimp only [t205763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219210_ok,t219211_ok,t219212_ok]
  decide +kernel
def t205762 : CertTree := (.conflictDup 4 6 7 9)
theorem t205762_ok : checkTreeNode 11 72 13 [2,3,0,7,1,12,11,9,4,6] [] [] t205762 = true := by
  decide +kernel
def t205761 : CertTree := (.conflictDup 2 4 7 10)
theorem t205761_ok : checkTreeNode 11 72 13 [2,3,12,7,1,0,11,9,4,6] [] [] t205761 = true := by
  decide +kernel
def t205760 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205760_ok : checkTreeNode 11 72 13 [2,3,0,7,1,0,11,9,4,6] [12] [] t205760 = true := by
  decide +kernel
def t205759 : CertTree := (.conflictDup 5 7 7 10)
theorem t205759_ok : checkTreeNode 11 72 13 [2,3,0,7,1,12,9,11,4,6] [] [] t205759 = true := by
  decide +kernel
def t205758 : CertTree := (.conflictDup 1 3 7 9)
theorem t205758_ok : checkTreeNode 11 72 13 [2,3,12,7,1,0,9,11,4,6] [] [] t205758 = true := by
  decide +kernel
def t205757 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205757_ok : checkTreeNode 11 72 13 [2,3,0,7,1,0,9,11,4,6] [12] [] t205757 = true := by
  decide +kernel
def t205756 : CertTree := (.branch false t219207 [(2,t219208),(7,t219209)])
theorem t205756_ok : checkTreeNode 11 72 13 [2,3,0,7,1,11,9,0,4,6] [] [] t205756 = true := by
  dsimp only [t205756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219207_ok,t219208_ok,t219209_ok]
  decide +kernel
def t180942 : CertTree := (.conflictDup 4 6 8 10)
theorem t180942_ok : checkTreeNode 11 72 12 [2,3,0,6,1,11,10,9,8,4] [] [] t180942 = true := by
  decide +kernel
def t180941 : CertTree := (.conflictDup 1 5 7 10)
theorem t180941_ok : checkTreeNode 11 72 12 [2,3,11,6,1,0,10,9,8,4] [] [] t180941 = true := by
  decide +kernel
def t180940 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180940_ok : checkTreeNode 11 72 12 [2,3,0,6,1,0,10,9,8,4] [11] [] t180940 = true := by
  decide +kernel
def t180939 : CertTree := (.conflictDup 4 6 8 10)
theorem t180939_ok : checkTreeNode 11 72 12 [2,3,0,6,1,11,9,10,8,4] [] [] t180939 = true := by
  decide +kernel
def t180938 : CertTree := (.conflictDup 0 4 7 10)
theorem t180938_ok : checkTreeNode 11 72 12 [2,3,11,6,1,0,9,10,8,4] [] [] t180938 = true := by
  decide +kernel
def t180937 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180937_ok : checkTreeNode 11 72 12 [2,3,0,6,1,0,9,10,8,4] [11] [] t180937 = true := by
  decide +kernel
def t180936 : CertTree := (.advance 8 10 t205796)
theorem t180936_ok : checkTreeNode 11 72 12 [2,3,0,6,1,10,9,0,8,4] [] [] t180936 = true := by
  dsimp only [t180936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205796_ok]
  decide +kernel
def t180935 : CertTree := (.advance 8 10 t205795)
theorem t180935_ok : checkTreeNode 11 72 12 [2,3,0,6,1,9,0,11,8,4] [] [] t180935 = true := by
  dsimp only [t180935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205795_ok]
  decide +kernel
def t180934 : CertTree := (.dual 10000 [(1111,p 0x2a420e2c518828c2),(5556,p 0x4210)] [])
theorem t180934_ok : checkTreeNode 11 72 12 [2,3,0,6,1,9,11,0,8,4] [] [] t180934 = true := by
  decide +kernel
def t180933 : CertTree := (.conflictDup 0 3 3 6)
theorem t180933_ok : checkTreeNode 11 72 12 [2,3,11,6,1,9,0,0,8,4] [] [] t180933 = true := by
  decide +kernel
def t180932 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x113c739818c6)] [])
theorem t180932_ok : checkTreeNode 11 72 12 [2,3,0,6,1,9,0,0,8,4] [11] [] t180932 = true := by
  decide +kernel
def t180931 : CertTree := (.conflictDup 5 7 7 10)
theorem t180931_ok : checkTreeNode 11 72 12 [2,3,0,6,1,11,10,8,9,4] [] [] t180931 = true := by
  decide +kernel
def t180930 : CertTree := (.conflictDup 1 5 7 10)
theorem t180930_ok : checkTreeNode 11 72 12 [2,3,11,6,1,0,10,8,9,4] [] [] t180930 = true := by
  decide +kernel
def t180929 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180929_ok : checkTreeNode 11 72 12 [2,3,0,6,1,0,10,8,9,4] [11] [] t180929 = true := by
  decide +kernel
def t180928 : CertTree := (.conflictDup 3 6 7 9)
theorem t180928_ok : checkTreeNode 11 72 12 [2,3,0,6,1,11,9,8,10,4] [] [] t180928 = true := by
  decide +kernel
def t180927 : CertTree := (.conflictDup 1 3 8 10)
theorem t180927_ok : checkTreeNode 11 72 12 [2,3,11,6,1,0,9,8,10,4] [] [] t180927 = true := by
  decide +kernel
def t180926 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180926_ok : checkTreeNode 11 72 12 [2,3,0,6,1,0,9,8,10,4] [11] [] t180926 = true := by
  decide +kernel
def t180925 : CertTree := (.conflictDup 5 7 7 9)
theorem t180925_ok : checkTreeNode 11 72 12 [2,3,0,6,1,11,8,10,9,4] [] [] t180925 = true := by
  decide +kernel
def t180924 : CertTree := (.conflictDup 0 5 7 10)
theorem t180924_ok : checkTreeNode 11 72 12 [2,3,11,6,1,0,8,10,9,4] [] [] t180924 = true := by
  decide +kernel
def t180923 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t180923_ok : checkTreeNode 11 72 12 [2,3,0,6,1,0,8,10,9,4] [11] [] t180923 = true := by
  decide +kernel
def t180922 : CertTree := (.branch false t205792 [(2,t205793),(7,t205794)])
theorem t180922_ok : checkTreeNode 11 72 12 [2,3,0,6,1,10,8,0,9,4] [] [] t180922 = true := by
  dsimp only [t180922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205792_ok,t205793_ok,t205794_ok]
  decide +kernel
def t180921 : CertTree := (.conflictDup 5 7 7 9)
theorem t180921_ok : checkTreeNode 11 72 12 [2,3,0,6,1,11,8,9,10,4] [] [] t180921 = true := by
  decide +kernel
def t180920 : CertTree := (.conflictDup 1 3 8 10)
theorem t180920_ok : checkTreeNode 11 72 12 [2,3,11,6,1,0,8,9,10,4] [] [] t180920 = true := by
  decide +kernel
def t180919 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180919_ok : checkTreeNode 11 72 12 [2,3,0,6,1,0,8,9,10,4] [11] [] t180919 = true := by
  decide +kernel
def t180918 : CertTree := (.advance 8 10 t205791)
theorem t180918_ok : checkTreeNode 11 72 12 [2,3,6,0,1,0,10,7,8,4] [] [] t180918 = true := by
  dsimp only [t180918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205791_ok]
  decide +kernel
def t180917 : CertTree := (.branch false t205788 [(3,t205789),(5,t205790)])
theorem t180917_ok : checkTreeNode 11 72 12 [2,3,6,0,1,0,8,7,10,4] [] [] t180917 = true := by
  dsimp only [t180917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205788_ok,t205789_ok,t205790_ok]
  decide +kernel
def t180916 : CertTree := (.advance 8 10 t205787)
theorem t180916_ok : checkTreeNode 11 72 12 [2,3,6,0,1,0,7,10,8,4] [] [] t180916 = true := by
  dsimp only [t180916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205787_ok]
  decide +kernel
def t180915 : CertTree := (.branch false t205784 [(3,t205785),(5,t205786)])
theorem t180915_ok : checkTreeNode 11 72 12 [2,3,6,0,1,0,7,8,10,4] [] [] t180915 = true := by
  dsimp only [t180915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205784_ok,t205785_ok,t205786_ok]
  decide +kernel
def t180914 : CertTree := (.branch false t205780 [(2,t205781),(3,t205782),(6,t205783)])
theorem t180914_ok : checkTreeNode 11 72 12 [2,3,0,0,1,8,0,7,4,6] [] [] t180914 = true := by
  dsimp only [t180914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205780_ok,t205781_ok,t205782_ok,t205783_ok]
  decide +kernel
def t180913 : CertTree := (.branch false t205776 [(2,t205777),(5,t205778),(6,t205779)])
theorem t180913_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,0,7,4,6] [] [] t180913 = true := by
  dsimp only [t180913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205776_ok,t205777_ok,t205778_ok,t205779_ok]
  decide +kernel
def t180912 : CertTree := (.conflictDup 5 7 7 9)
theorem t180912_ok : checkTreeNode 11 72 12 [2,3,0,0,1,8,7,11,4,6] [] [] t180912 = true := by
  decide +kernel
def t180911 : CertTree := (.advance 3 5 t205775)
theorem t180911_ok : checkTreeNode 11 72 12 [2,3,0,11,1,8,7,0,4,6] [] [] t180911 = true := by
  dsimp only [t180911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205775_ok]
  decide +kernel
def t180910 : CertTree := (.conflictDup 0 3 4 7)
theorem t180910_ok : checkTreeNode 11 72 12 [2,3,11,0,1,8,7,0,4,6] [] [] t180910 = true := by
  decide +kernel
def t180909 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t180909_ok : checkTreeNode 11 72 12 [2,3,0,0,1,8,7,0,4,6] [11] [] t180909 = true := by
  decide +kernel
def t180908 : CertTree := (.branch false t205772 [(2,t205773),(5,t205774)])
theorem t180908_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,7,11,4,6] [] [] t180908 = true := by
  dsimp only [t180908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205772_ok,t205773_ok,t205774_ok]
  decide +kernel
def t180907 : CertTree := (.advance 4 6 t205771)
theorem t180907_ok : checkTreeNode 11 72 12 [2,3,0,8,1,11,7,0,4,6] [] [] t180907 = true := by
  dsimp only [t180907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205771_ok]
  decide +kernel
def t180906 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t180906_ok : checkTreeNode 11 72 12 [2,3,11,8,1,0,7,0,4,6] [] [] t180906 = true := by
  decide +kernel
def t180905 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180905_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,7,0,4,6] [11] [] t180905 = true := by
  decide +kernel
def t180904 : CertTree := (.conflictDup 4 7 7 10)
theorem t180904_ok : checkTreeNode 11 72 12 [2,3,0,0,1,7,11,9,4,6] [] [] t180904 = true := by
  decide +kernel
def t180903 : CertTree := (.conflictDup 3 6 7 10)
theorem t180903_ok : checkTreeNode 11 72 12 [2,3,0,11,1,7,0,9,4,6] [] [] t180903 = true := by
  decide +kernel
def t180902 : CertTree := (.branch false t205768 [(3,t205769),(6,t205770)])
theorem t180902_ok : checkTreeNode 11 72 12 [2,3,11,0,1,7,0,9,4,6] [] [] t180902 = true := by
  dsimp only [t180902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205768_ok,t205769_ok,t205770_ok]
  decide +kernel
def t180901 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t180901_ok : checkTreeNode 11 72 12 [2,3,0,0,1,7,0,9,4,6] [11] [] t180901 = true := by
  decide +kernel
def t180900 : CertTree := (.branch false t205765 [(2,t205766),(3,t205767)])
theorem t180900_ok : checkTreeNode 11 72 12 [2,3,0,0,1,7,9,11,4,6] [] [] t180900 = true := by
  dsimp only [t180900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205765_ok,t205766_ok,t205767_ok]
  decide +kernel
def t180899 : CertTree := (.advance 3 5 t205764)
theorem t180899_ok : checkTreeNode 11 72 12 [2,3,0,11,1,7,9,0,4,6] [] [] t180899 = true := by
  dsimp only [t180899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205764_ok]
  decide +kernel
def t180898 : CertTree := (.conflictDup 0 3 5 7)
theorem t180898_ok : checkTreeNode 11 72 12 [2,3,11,0,1,7,9,0,4,6] [] [] t180898 = true := by
  decide +kernel
def t180897 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t180897_ok : checkTreeNode 11 72 12 [2,3,0,0,1,7,9,0,4,6] [11] [] t180897 = true := by
  decide +kernel
def t180896 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t180896_ok : checkTreeNode 11 72 12 [2,3,9,0,1,7,0,11,4,6] [] [] t180896 = true := by
  decide +kernel
def t180895 : CertTree := (.advance 1 3 t205763)
theorem t180895_ok : checkTreeNode 11 72 12 [2,3,9,0,1,7,11,0,4,6] [] [] t180895 = true := by
  dsimp only [t180895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205763_ok]
  decide +kernel
def t180894 : CertTree := (.conflictDup 1 3 3 5)
theorem t180894_ok : checkTreeNode 11 72 12 [2,3,9,11,1,7,0,0,4,6] [] [] t180894 = true := by
  decide +kernel
def t180893 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t180893_ok : checkTreeNode 11 72 12 [2,3,9,0,1,7,0,0,4,6] [11] [] t180893 = true := by
  decide +kernel
def t180892 : CertTree := (.branch false t205760 [(2,t205761),(5,t205762)])
theorem t180892_ok : checkTreeNode 11 72 12 [2,3,0,7,1,0,11,9,4,6] [] [] t180892 = true := by
  dsimp only [t180892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205760_ok,t205761_ok,t205762_ok]
  decide +kernel
def t180891 : CertTree := (.conflictDup 3 6 7 10)
theorem t180891_ok : checkTreeNode 11 72 12 [2,3,0,7,1,11,0,9,4,6] [] [] t180891 = true := by
  decide +kernel
def t180890 : CertTree := (.conflictDup 2 5 7 10)
theorem t180890_ok : checkTreeNode 11 72 12 [2,3,11,7,1,0,0,9,4,6] [] [] t180890 = true := by
  decide +kernel
def t180889 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t180889_ok : checkTreeNode 11 72 12 [2,3,0,7,1,0,0,9,4,6] [11] [] t180889 = true := by
  decide +kernel
def t180888 : CertTree := (.branch false t205757 [(2,t205758),(5,t205759)])
theorem t180888_ok : checkTreeNode 11 72 12 [2,3,0,7,1,0,9,11,4,6] [] [] t180888 = true := by
  dsimp only [t180888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205757_ok,t205758_ok,t205759_ok]
  decide +kernel
def t180887 : CertTree := (.advance 4 6 t205756)
theorem t180887_ok : checkTreeNode 11 72 12 [2,3,0,7,1,11,9,0,4,6] [] [] t180887 = true := by
  dsimp only [t180887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205756_ok]
  decide +kernel
def t180886 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t180886_ok : checkTreeNode 11 72 12 [2,3,11,7,1,0,9,0,4,6] [] [] t180886 = true := by
  decide +kernel
def t180885 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180885_ok : checkTreeNode 11 72 12 [2,3,0,7,1,0,9,0,4,6] [11] [] t180885 = true := by
  decide +kernel
def t147314 : CertTree := (.branch false t180940 [(2,t180941),(5,t180942)])
theorem t147314_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,10,9,8,4] [] [] t147314 = true := by
  dsimp only [t147314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180940_ok,t180941_ok,t180942_ok]
  decide +kernel
def t147313 : CertTree := (.conflictDup 3 6 7 9)
theorem t147313_ok : checkTreeNode 11 72 11 [2,3,0,6,1,10,0,9,8,4] [] [] t147313 = true := by
  decide +kernel
def t147312 : CertTree := (.conflictDup 0 4 7 10)
theorem t147312_ok : checkTreeNode 11 72 11 [2,3,10,6,1,0,0,9,8,4] [] [] t147312 = true := by
  decide +kernel
def t147311 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t147311_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,0,9,8,4] [10] [] t147311 = true := by
  decide +kernel
def t147310 : CertTree := (.branch false t180937 [(2,t180938),(5,t180939)])
theorem t147310_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,9,10,8,4] [] [] t147310 = true := by
  dsimp only [t147310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180937_ok,t180938_ok,t180939_ok]
  decide +kernel
def t147309 : CertTree := (.advance 4 6 t180936)
theorem t147309_ok : checkTreeNode 11 72 11 [2,3,0,6,1,10,9,0,8,4] [] [] t147309 = true := by
  dsimp only [t147309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180936_ok]
  decide +kernel
def t147308 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t147308_ok : checkTreeNode 11 72 11 [2,3,10,6,1,0,9,0,8,4] [] [] t147308 = true := by
  decide +kernel
def t147307 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t147307_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,9,0,8,4] [10] [] t147307 = true := by
  decide +kernel
def t147306 : CertTree := (.branch false t180932 [(2,t180933),(6,t180934),(7,t180935)])
theorem t147306_ok : checkTreeNode 11 72 11 [2,3,0,6,1,9,0,0,8,4] [] [] t147306 = true := by
  dsimp only [t147306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180932_ok,t180933_ok,t180934_ok,t180935_ok]
  decide +kernel
def t147305 : CertTree := (.branch false t180929 [(2,t180930),(5,t180931)])
theorem t147305_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,10,8,9,4] [] [] t147305 = true := by
  dsimp only [t147305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180929_ok,t180930_ok,t180931_ok]
  decide +kernel
def t147304 : CertTree := (.conflictDup 3 6 7 9)
theorem t147304_ok : checkTreeNode 11 72 11 [2,3,0,6,1,10,0,8,9,4] [] [] t147304 = true := by
  decide +kernel
def t147303 : CertTree := (.conflictDup 1 3 8 10)
theorem t147303_ok : checkTreeNode 11 72 11 [2,3,10,6,1,0,0,8,9,4] [] [] t147303 = true := by
  decide +kernel
def t147302 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t147302_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,0,8,9,4] [10] [] t147302 = true := by
  decide +kernel
def t147301 : CertTree := (.branch false t180926 [(2,t180927),(5,t180928)])
theorem t147301_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,9,8,10,4] [] [] t147301 = true := by
  dsimp only [t147301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180926_ok,t180927_ok,t180928_ok]
  decide +kernel
def t147300 : CertTree := (.conflictDup 3 6 6 8)
theorem t147300_ok : checkTreeNode 11 72 11 [2,3,0,6,1,10,9,8,0,4] [] [] t147300 = true := by
  decide +kernel
def t147299 : CertTree := (.conflictDup 2 5 6 8)
theorem t147299_ok : checkTreeNode 11 72 11 [2,3,10,6,1,0,9,8,0,4] [] [] t147299 = true := by
  decide +kernel
def t147298 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t147298_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,9,8,0,4] [10] [] t147298 = true := by
  decide +kernel
def t147297 : CertTree := (.branch false t180923 [(2,t180924),(5,t180925)])
theorem t147297_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,8,10,9,4] [] [] t147297 = true := by
  dsimp only [t147297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180923_ok,t180924_ok,t180925_ok]
  decide +kernel
def t147296 : CertTree := (.advance 4 6 t180922)
theorem t147296_ok : checkTreeNode 11 72 11 [2,3,0,6,1,10,8,0,9,4] [] [] t147296 = true := by
  dsimp only [t147296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180922_ok]
  decide +kernel
def t147295 : CertTree := (.conflictDup 1 3 8 10)
theorem t147295_ok : checkTreeNode 11 72 11 [2,3,10,6,1,0,8,0,9,4] [] [] t147295 = true := by
  decide +kernel
def t147294 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t147294_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,8,0,9,4] [10] [] t147294 = true := by
  decide +kernel
def t147293 : CertTree := (.branch false t180919 [(2,t180920),(5,t180921)])
theorem t147293_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,8,9,10,4] [] [] t147293 = true := by
  dsimp only [t147293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180919_ok,t180920_ok,t180921_ok]
  decide +kernel
def t147292 : CertTree := (.conflictDup 3 6 6 8)
theorem t147292_ok : checkTreeNode 11 72 11 [2,3,0,6,1,10,8,9,0,4] [] [] t147292 = true := by
  decide +kernel
def t147291 : CertTree := (.conflictDup 2 5 6 8)
theorem t147291_ok : checkTreeNode 11 72 11 [2,3,10,6,1,0,8,9,0,4] [] [] t147291 = true := by
  decide +kernel
def t147290 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t147290_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,8,9,0,4] [10] [] t147290 = true := by
  decide +kernel
def t147289 : CertTree := (.advance 0 3 t180918)
theorem t147289_ok : checkTreeNode 11 72 11 [2,3,6,0,1,0,10,7,8,4] [] [] t147289 = true := by
  dsimp only [t147289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180918_ok]
  decide +kernel
def t147288 : CertTree := (.conflictDup 0 3 4 6)
theorem t147288_ok : checkTreeNode 11 72 11 [2,3,6,0,1,10,0,7,8,4] [] [] t147288 = true := by
  decide +kernel
def t147287 : CertTree := (.conflictDup 1 4 7 10)
theorem t147287_ok : checkTreeNode 11 72 11 [2,3,6,10,1,0,0,7,8,4] [] [] t147287 = true := by
  decide +kernel
def t147286 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t147286_ok : checkTreeNode 11 72 11 [2,3,6,0,1,0,0,7,8,4] [10] [] t147286 = true := by
  decide +kernel
def t147285 : CertTree := (.advance 0 3 t180917)
theorem t147285_ok : checkTreeNode 11 72 11 [2,3,6,0,1,0,8,7,10,4] [] [] t147285 = true := by
  dsimp only [t147285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180917_ok]
  decide +kernel
def t147284 : CertTree := (.conflictDup 0 3 4 6)
theorem t147284_ok : checkTreeNode 11 72 11 [2,3,6,0,1,10,8,7,0,4] [] [] t147284 = true := by
  decide +kernel
def t147283 : CertTree := (.conflictDup 0 3 3 5)
theorem t147283_ok : checkTreeNode 11 72 11 [2,3,6,10,1,0,8,7,0,4] [] [] t147283 = true := by
  decide +kernel
def t147282 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t147282_ok : checkTreeNode 11 72 11 [2,3,6,0,1,0,8,7,0,4] [10] [] t147282 = true := by
  decide +kernel
def t147281 : CertTree := (.advance 0 3 t180916)
theorem t147281_ok : checkTreeNode 11 72 11 [2,3,6,0,1,0,7,10,8,4] [] [] t147281 = true := by
  dsimp only [t147281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180916_ok]
  decide +kernel
def t147280 : CertTree := (.conflictDup 0 3 4 6)
theorem t147280_ok : checkTreeNode 11 72 11 [2,3,6,0,1,10,7,0,8,4] [] [] t147280 = true := by
  decide +kernel
def t147279 : CertTree := (.conflictDup 0 3 3 5)
theorem t147279_ok : checkTreeNode 11 72 11 [2,3,6,10,1,0,7,0,8,4] [] [] t147279 = true := by
  decide +kernel
def t147278 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t147278_ok : checkTreeNode 11 72 11 [2,3,6,0,1,0,7,0,8,4] [10] [] t147278 = true := by
  decide +kernel
def t147277 : CertTree := (.advance 0 3 t180915)
theorem t147277_ok : checkTreeNode 11 72 11 [2,3,6,0,1,0,7,8,10,4] [] [] t147277 = true := by
  dsimp only [t147277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180915_ok]
  decide +kernel
def t147276 : CertTree := (.conflictDup 0 3 4 6)
theorem t147276_ok : checkTreeNode 11 72 11 [2,3,6,0,1,10,7,8,0,4] [] [] t147276 = true := by
  decide +kernel
def t147275 : CertTree := (.conflictDup 0 3 3 5)
theorem t147275_ok : checkTreeNode 11 72 11 [2,3,6,10,1,0,7,8,0,4] [] [] t147275 = true := by
  decide +kernel
def t147274 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t147274_ok : checkTreeNode 11 72 11 [2,3,6,0,1,0,7,8,0,4] [10] [] t147274 = true := by
  decide +kernel
def t147273 : CertTree := (.advance 7 9 t180914)
theorem t147273_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,0,7,4,6] [] [] t147273 = true := by
  dsimp only [t147273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180914_ok]
  decide +kernel
def t147272 : CertTree := (.advance 7 9 t180913)
theorem t147272_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,0,7,4,6] [] [] t147272 = true := by
  dsimp only [t147272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180913_ok]
  decide +kernel
def t147271 : CertTree := (.branch false t180909 [(2,t180910),(3,t180911),(7,t180912)])
theorem t147271_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,7,0,4,6] [] [] t147271 = true := by
  dsimp only [t147271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180909_ok,t180910_ok,t180911_ok,t180912_ok]
  decide +kernel
def t147270 : CertTree := (.branch false t180905 [(2,t180906),(5,t180907),(7,t180908)])
theorem t147270_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,7,0,4,6] [] [] t147270 = true := by
  dsimp only [t147270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180905_ok,t180906_ok,t180907_ok,t180908_ok]
  decide +kernel
def t147269 : CertTree := (.branch false t180901 [(2,t180902),(3,t180903),(6,t180904)])
theorem t147269_ok : checkTreeNode 11 72 11 [2,3,0,0,1,7,0,9,4,6] [] [] t147269 = true := by
  dsimp only [t147269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180901_ok,t180902_ok,t180903_ok,t180904_ok]
  decide +kernel
def t147268 : CertTree := (.branch false t180897 [(2,t180898),(3,t180899),(7,t180900)])
theorem t147268_ok : checkTreeNode 11 72 11 [2,3,0,0,1,7,9,0,4,6] [] [] t147268 = true := by
  dsimp only [t147268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180897_ok,t180898_ok,t180899_ok,t180900_ok]
  decide +kernel
def t147267 : CertTree := (.branch false t180893 [(3,t180894),(6,t180895),(7,t180896)])
theorem t147267_ok : checkTreeNode 11 72 11 [2,3,9,0,1,7,0,0,4,6] [] [] t147267 = true := by
  dsimp only [t147267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180893_ok,t180894_ok,t180895_ok,t180896_ok]
  decide +kernel
def t147266 : CertTree := (.branch false t180889 [(2,t180890),(5,t180891),(6,t180892)])
theorem t147266_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,0,9,4,6] [] [] t147266 = true := by
  dsimp only [t147266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180889_ok,t180890_ok,t180891_ok,t180892_ok]
  decide +kernel
def t147265 : CertTree := (.branch false t180885 [(2,t180886),(5,t180887),(7,t180888)])
theorem t147265_ok : checkTreeNode 11 72 11 [2,3,0,7,1,0,9,0,4,6] [] [] t147265 = true := by
  dsimp only [t147265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180885_ok,t180886_ok,t180887_ok,t180888_ok]
  decide +kernel
def t108037 : CertTree := (.branch false t147311 [(2,t147312),(5,t147313),(6,t147314)])
theorem t108037_ok : checkTreeNode 11 72 10 [2,3,0,6,1,0,0,9,8,4] [] [] t108037 = true := by
  dsimp only [t108037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147311_ok,t147312_ok,t147313_ok,t147314_ok]
  decide +kernel
def t108036 : CertTree := (.branch false t147307 [(2,t147308),(5,t147309),(7,t147310)])
theorem t108036_ok : checkTreeNode 11 72 10 [2,3,0,6,1,0,9,0,8,4] [] [] t108036 = true := by
  dsimp only [t108036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147307_ok,t147308_ok,t147309_ok,t147310_ok]
  decide +kernel
def t108035 : CertTree := (.advance 4 6 t147306)
theorem t108035_ok : checkTreeNode 11 72 10 [2,3,0,6,1,9,0,0,8,4] [] [] t108035 = true := by
  dsimp only [t108035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147306_ok]
  decide +kernel
def t108034 : CertTree := (.conflictDup 1 3 8 10)
theorem t108034_ok : checkTreeNode 11 72 10 [2,3,9,6,1,0,0,0,8,4] [] [] t108034 = true := by
  decide +kernel
def t108033 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t108033_ok : checkTreeNode 11 72 10 [2,3,0,6,1,0,0,0,8,4] [9] [] t108033 = true := by
  decide +kernel
def t108032 : CertTree := (.branch false t147302 [(2,t147303),(5,t147304),(6,t147305)])
theorem t108032_ok : checkTreeNode 11 72 10 [2,3,0,6,1,0,0,8,9,4] [] [] t108032 = true := by
  dsimp only [t108032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147302_ok,t147303_ok,t147304_ok,t147305_ok]
  decide +kernel
def t108031 : CertTree := (.branch false t147298 [(2,t147299),(5,t147300),(8,t147301)])
theorem t108031_ok : checkTreeNode 11 72 10 [2,3,0,6,1,0,9,8,0,4] [] [] t108031 = true := by
  dsimp only [t108031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147298_ok,t147299_ok,t147300_ok,t147301_ok]
  decide +kernel
def t108030 : CertTree := (.dual 9998 [(833,p 0x54a4a0a90730839441c834618830c2),(1667,p 0x94a439ce),(3333,p 0x4a52)] [])
theorem t108030_ok : checkTreeNode 11 72 10 [2,3,0,6,1,9,0,8,0,4] [] [] t108030 = true := by
  decide +kernel
def t108029 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t108029_ok : checkTreeNode 11 72 10 [2,3,9,6,1,0,0,8,0,4] [] [] t108029 = true := by
  decide +kernel
def t108028 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t108028_ok : checkTreeNode 11 72 10 [2,3,0,6,1,0,0,8,0,4] [9] [] t108028 = true := by
  decide +kernel
def t108027 : CertTree := (.branch false t147294 [(2,t147295),(5,t147296),(7,t147297)])
theorem t108027_ok : checkTreeNode 11 72 10 [2,3,0,6,1,0,8,0,9,4] [] [] t108027 = true := by
  dsimp only [t108027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147294_ok,t147295_ok,t147296_ok,t147297_ok]
  decide +kernel
def t108026 : CertTree := (.branch false t147290 [(2,t147291),(5,t147292),(8,t147293)])
theorem t108026_ok : checkTreeNode 11 72 10 [2,3,0,6,1,0,8,9,0,4] [] [] t108026 = true := by
  dsimp only [t108026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147290_ok,t147291_ok,t147292_ok,t147293_ok]
  decide +kernel
def t108025 : CertTree := (.dual 11 [(1,p 0x5552907108308414420834618828c2),(2,p 0x264210)] [])
theorem t108025_ok : checkTreeNode 11 72 10 [2,3,0,6,1,9,8,0,0,4] [] [] t108025 = true := by
  decide +kernel
def t108024 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t108024_ok : checkTreeNode 11 72 10 [2,3,9,6,1,0,8,0,0,4] [] [] t108024 = true := by
  decide +kernel
def t108023 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t108023_ok : checkTreeNode 11 72 10 [2,3,0,6,1,0,8,0,0,4] [9] [] t108023 = true := by
  decide +kernel
def t108022 : CertTree := (.branch false t147286 [(3,t147287),(5,t147288),(6,t147289)])
theorem t108022_ok : checkTreeNode 11 72 10 [2,3,6,0,1,0,0,7,8,4] [] [] t108022 = true := by
  dsimp only [t108022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147286_ok,t147287_ok,t147288_ok,t147289_ok]
  decide +kernel
def t108021 : CertTree := (.branch false t147282 [(3,t147283),(5,t147284),(8,t147285)])
theorem t108021_ok : checkTreeNode 11 72 10 [2,3,6,0,1,0,8,7,0,4] [] [] t108021 = true := by
  dsimp only [t108021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147282_ok,t147283_ok,t147284_ok,t147285_ok]
  decide +kernel
def t108020 : CertTree := (.branch false t147278 [(3,t147279),(5,t147280),(7,t147281)])
theorem t108020_ok : checkTreeNode 11 72 10 [2,3,6,0,1,0,7,0,8,4] [] [] t108020 = true := by
  dsimp only [t108020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147278_ok,t147279_ok,t147280_ok,t147281_ok]
  decide +kernel
def t108019 : CertTree := (.branch false t147274 [(3,t147275),(5,t147276),(8,t147277)])
theorem t108019_ok : checkTreeNode 11 72 10 [2,3,6,0,1,0,7,8,0,4] [] [] t108019 = true := by
  dsimp only [t108019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147274_ok,t147275_ok,t147276_ok,t147277_ok]
  decide +kernel
def t108018 : CertTree := (.conflictDup 4 6 8 10)
theorem t108018_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,8,7,4,6] [] [] t108018 = true := by
  decide +kernel
def t108017 : CertTree := (.conflictDup 3 5 8 10)
theorem t108017_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,8,7,4,6] [] [] t108017 = true := by
  decide +kernel
def t108016 : CertTree := (.dual 2 [(1,p 0x3463142908)] [])
theorem t108016_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,8,7,4,6] [] [] t108016 = true := by
  decide +kernel
def t108015 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108015_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,8,7,4,6] [9] [] t108015 = true := by
  decide +kernel
def t108014 : CertTree := (.advance 8 10 t147273)
theorem t108014_ok : checkTreeNode 11 72 10 [2,3,0,0,1,8,0,7,4,6] [] [] t108014 = true := by
  dsimp only [t108014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147273_ok]
  decide +kernel
def t108013 : CertTree := (.advance 8 10 t147272)
theorem t108013_ok : checkTreeNode 11 72 10 [2,3,0,8,1,0,0,7,4,6] [] [] t108013 = true := by
  dsimp only [t108013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147272_ok]
  decide +kernel
def t108012 : CertTree := (.conflictDup 4 6 8 10)
theorem t108012_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,7,8,4,6] [] [] t108012 = true := by
  decide +kernel
def t108011 : CertTree := (.conflictDup 3 5 8 10)
theorem t108011_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,7,8,4,6] [] [] t108011 = true := by
  decide +kernel
def t108010 : CertTree := (.conflictDup 1 3 7 9)
theorem t108010_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,7,8,4,6] [] [] t108010 = true := by
  decide +kernel
def t108009 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108009_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,7,8,4,6] [9] [] t108009 = true := by
  decide +kernel
def t108008 : CertTree := (.advance 8 10 t147271)
theorem t108008_ok : checkTreeNode 11 72 10 [2,3,0,0,1,8,7,0,4,6] [] [] t108008 = true := by
  dsimp only [t108008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147271_ok]
  decide +kernel
def t108007 : CertTree := (.advance 8 10 t147270)
theorem t108007_ok : checkTreeNode 11 72 10 [2,3,0,8,1,0,7,0,4,6] [] [] t108007 = true := by
  dsimp only [t108007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147270_ok]
  decide +kernel
def t108006 : CertTree := (.conflictDup 0 3 7 9)
theorem t108006_ok : checkTreeNode 11 72 10 [2,3,8,0,1,0,7,9,4,6] [] [] t108006 = true := by
  decide +kernel
def t108005 : CertTree := (.conflictDup 4 6 8 10)
theorem t108005_ok : checkTreeNode 11 72 10 [2,3,8,0,1,9,7,0,4,6] [] [] t108005 = true := by
  decide +kernel
def t108004 : CertTree := (.conflictDup 3 5 8 10)
theorem t108004_ok : checkTreeNode 11 72 10 [2,3,8,9,1,0,7,0,4,6] [] [] t108004 = true := by
  decide +kernel
def t108003 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t108003_ok : checkTreeNode 11 72 10 [2,3,8,0,1,0,7,0,4,6] [9] [] t108003 = true := by
  decide +kernel
def t108002 : CertTree := (.advance 8 10 t147269)
theorem t108002_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,0,9,4,6] [] [] t108002 = true := by
  dsimp only [t108002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147269_ok]
  decide +kernel
def t108001 : CertTree := (.advance 8 10 t147268)
theorem t108001_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,9,0,4,6] [] [] t108001 = true := by
  dsimp only [t108001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147268_ok]
  decide +kernel
def t108000 : CertTree := (.conflictDup 3 5 8 10)
theorem t108000_ok : checkTreeNode 11 72 10 [2,3,0,9,1,7,0,0,4,6] [] [] t108000 = true := by
  decide +kernel
def t107999 : CertTree := (.advance 8 10 t147267)
theorem t107999_ok : checkTreeNode 11 72 10 [2,3,9,0,1,7,0,0,4,6] [] [] t107999 = true := by
  dsimp only [t107999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147267_ok]
  decide +kernel
def t107998 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107998_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,0,0,4,6] [9] [] t107998 = true := by
  decide +kernel
def t107997 : CertTree := (.advance 8 10 t147266)
theorem t107997_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,0,9,4,6] [] [] t107997 = true := by
  dsimp only [t107997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147266_ok]
  decide +kernel
def t107996 : CertTree := (.advance 8 10 t147265)
theorem t107996_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,9,0,4,6] [] [] t107996 = true := by
  dsimp only [t107996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147265_ok]
  decide +kernel
def t107995 : CertTree := (.conflictDup 4 6 8 10)
theorem t107995_ok : checkTreeNode 11 72 10 [2,3,0,7,1,9,0,0,4,6] [] [] t107995 = true := by
  decide +kernel
def t107994 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t107994_ok : checkTreeNode 11 72 10 [2,3,9,7,1,0,0,0,4,6] [] [] t107994 = true := by
  decide +kernel
def t107993 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107993_ok : checkTreeNode 11 72 10 [2,3,0,7,1,0,0,0,4,6] [9] [] t107993 = true := by
  decide +kernel
def t68585 : CertTree := (.branch false t108033 [(2,t108034),(5,t108035),(6,t108036),(7,t108037)])
theorem t68585_ok : checkTreeNode 11 72 9 [2,3,0,6,1,0,0,0,8,4] [] [] t68585 = true := by
  dsimp only [t68585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108033_ok,t108034_ok,t108035_ok,t108036_ok,t108037_ok]
  decide +kernel
def t68584 : CertTree := (.branch false t108028 [(2,t108029),(5,t108030),(6,t108031),(8,t108032)])
theorem t68584_ok : checkTreeNode 11 72 9 [2,3,0,6,1,0,0,8,0,4] [] [] t68584 = true := by
  dsimp only [t68584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108028_ok,t108029_ok,t108030_ok,t108031_ok,t108032_ok]
  decide +kernel
def t68583 : CertTree := (.branch false t108023 [(2,t108024),(5,t108025),(7,t108026),(8,t108027)])
theorem t68583_ok : checkTreeNode 11 72 9 [2,3,0,6,1,0,8,0,0,4] [] [] t68583 = true := by
  dsimp only [t68583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108023_ok,t108024_ok,t108025_ok,t108026_ok,t108027_ok]
  decide +kernel
def t68582 : CertTree := (.dual 9997 [(833,p 0xaaaa90730839441c834618830c2),(1667,p 0xaa239ce),(833,p 0x264210)] [])
theorem t68582_ok : checkTreeNode 11 72 9 [2,3,0,6,1,8,0,0,0,4] [] [] t68582 = true := by
  decide +kernel
def t68581 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t68581_ok : checkTreeNode 11 72 9 [2,3,8,6,1,0,0,0,0,4] [] [] t68581 = true := by
  decide +kernel
def t68580 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t68580_ok : checkTreeNode 11 72 9 [2,3,0,6,1,0,0,0,0,4] [8] [] t68580 = true := by
  decide +kernel
def t68579 : CertTree := (.advance 1 3 t108022)
theorem t68579_ok : checkTreeNode 11 72 9 [2,3,6,0,1,0,0,7,8,4] [] [] t68579 = true := by
  dsimp only [t68579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108022_ok]
  decide +kernel
def t68578 : CertTree := (.advance 1 3 t108021)
theorem t68578_ok : checkTreeNode 11 72 9 [2,3,6,0,1,0,8,7,0,4] [] [] t68578 = true := by
  dsimp only [t68578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108021_ok]
  decide +kernel
def t68577 : CertTree := (.conflictDup 1 3 4 6)
theorem t68577_ok : checkTreeNode 11 72 9 [2,3,6,0,1,8,0,7,0,4] [] [] t68577 = true := by
  decide +kernel
def t68576 : CertTree := (.conflictDup 1 3 3 5)
theorem t68576_ok : checkTreeNode 11 72 9 [2,3,6,8,1,0,0,7,0,4] [] [] t68576 = true := by
  decide +kernel
def t68575 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t68575_ok : checkTreeNode 11 72 9 [2,3,6,0,1,0,0,7,0,4] [8] [] t68575 = true := by
  decide +kernel
def t68574 : CertTree := (.advance 1 3 t108020)
theorem t68574_ok : checkTreeNode 11 72 9 [2,3,6,0,1,0,7,0,8,4] [] [] t68574 = true := by
  dsimp only [t68574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108020_ok]
  decide +kernel
def t68573 : CertTree := (.advance 1 3 t108019)
theorem t68573_ok : checkTreeNode 11 72 9 [2,3,6,0,1,0,7,8,0,4] [] [] t68573 = true := by
  dsimp only [t68573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108019_ok]
  decide +kernel
def t68572 : CertTree := (.conflictDup 1 3 4 6)
theorem t68572_ok : checkTreeNode 11 72 9 [2,3,6,0,1,8,7,0,0,4] [] [] t68572 = true := by
  decide +kernel
def t68571 : CertTree := (.conflictDup 1 3 3 5)
theorem t68571_ok : checkTreeNode 11 72 9 [2,3,6,8,1,0,7,0,0,4] [] [] t68571 = true := by
  decide +kernel
def t68570 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t68570_ok : checkTreeNode 11 72 9 [2,3,6,0,1,0,7,0,0,4] [8] [] t68570 = true := by
  decide +kernel
def t68569 : CertTree := (.branch false t108015 [(2,t108016),(3,t108017),(5,t108018)])
theorem t68569_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,8,7,4,6] [] [] t68569 = true := by
  dsimp only [t68569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108015_ok,t108016_ok,t108017_ok,t108018_ok]
  decide +kernel
def t68568 : CertTree := (.advance 4 6 t108014)
theorem t68568_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,0,7,4,6] [] [] t68568 = true := by
  dsimp only [t68568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108014_ok]
  decide +kernel
def t68567 : CertTree := (.advance 3 5 t108013)
theorem t68567_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,0,7,4,6] [] [] t68567 = true := by
  dsimp only [t68567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108013_ok]
  decide +kernel
def t68566 : CertTree := (.conflictDup 1 3 7 9)
theorem t68566_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,0,7,4,6] [] [] t68566 = true := by
  decide +kernel
def t68565 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t68565_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,0,7,4,6] [8] [] t68565 = true := by
  decide +kernel
def t68564 : CertTree := (.branch false t108009 [(2,t108010),(3,t108011),(5,t108012)])
theorem t68564_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,7,8,4,6] [] [] t68564 = true := by
  dsimp only [t68564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108009_ok,t108010_ok,t108011_ok,t108012_ok]
  decide +kernel
def t68563 : CertTree := (.advance 4 6 t108008)
theorem t68563_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,7,0,4,6] [] [] t68563 = true := by
  dsimp only [t68563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108008_ok]
  decide +kernel
def t68562 : CertTree := (.advance 3 5 t108007)
theorem t68562_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,7,0,4,6] [] [] t68562 = true := by
  dsimp only [t68562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108007_ok]
  decide +kernel
def t68561 : CertTree := (.branch false t108003 [(3,t108004),(5,t108005),(7,t108006)])
theorem t68561_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,7,0,4,6] [] [] t68561 = true := by
  dsimp only [t68561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108003_ok,t108004_ok,t108005_ok,t108006_ok]
  decide +kernel
def t68560 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t68560_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,7,0,4,6] [8] [] t68560 = true := by
  decide +kernel
def t68559 : CertTree := (.branch false t107998 [(2,t107999),(3,t108000),(6,t108001),(7,t108002)])
theorem t68559_ok : checkTreeNode 11 72 9 [2,3,0,0,1,7,0,0,4,6] [] [] t68559 = true := by
  dsimp only [t68559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107998_ok,t107999_ok,t108000_ok,t108001_ok,t108002_ok]
  decide +kernel
def t68558 : CertTree := (.branch false t107993 [(2,t107994),(5,t107995),(6,t107996),(7,t107997)])
theorem t68558_ok : checkTreeNode 11 72 9 [2,3,0,7,1,0,0,0,4,6] [] [] t68558 = true := by
  dsimp only [t68558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107993_ok,t107994_ok,t107995_ok,t107996_ok,t107997_ok]
  decide +kernel
def t36904 : CertTree := (.branch false t68580 [(2,t68581),(5,t68582),(6,t68583),(7,t68584),(8,t68585)])
theorem t36904_ok : checkTreeNode 11 72 8 [2,3,0,6,1,0,0,0,0,4] [] [] t36904 = true := by
  dsimp only [t36904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68580_ok,t68581_ok,t68582_ok,t68583_ok,t68584_ok,t68585_ok]
  decide +kernel
def t36903 : CertTree := (.conflictDup 0 3 8 10)
theorem t36903_ok : checkTreeNode 11 72 8 [2,3,6,0,1,0,0,0,7,4] [] [] t36903 = true := by
  decide +kernel
def t36902 : CertTree := (.branch false t68575 [(3,t68576),(5,t68577),(6,t68578),(8,t68579)])
theorem t36902_ok : checkTreeNode 11 72 8 [2,3,6,0,1,0,0,7,0,4] [] [] t36902 = true := by
  dsimp only [t36902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68575_ok,t68576_ok,t68577_ok,t68578_ok,t68579_ok]
  decide +kernel
def t36901 : CertTree := (.branch false t68570 [(3,t68571),(5,t68572),(7,t68573),(8,t68574)])
theorem t36901_ok : checkTreeNode 11 72 8 [2,3,6,0,1,0,7,0,0,4] [] [] t36901 = true := by
  dsimp only [t36901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68570_ok,t68571_ok,t68572_ok,t68573_ok,t68574_ok]
  decide +kernel
def t36900 : CertTree := (.dual 10000 [(1111,p 0xaaa890730739468c41852082102),(1111,p 0xaa239ce),(3334,p 0x9a239ce)] [])
theorem t36900_ok : checkTreeNode 11 72 8 [2,3,6,0,1,7,0,0,0,4] [] [] t36900 = true := by
  decide +kernel
def t36899 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t36899_ok : checkTreeNode 11 72 8 [2,3,6,7,1,0,0,0,0,4] [] [] t36899 = true := by
  decide +kernel
def t36898 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t36898_ok : checkTreeNode 11 72 8 [2,3,6,0,1,0,0,0,0,4] [7] [] t36898 = true := by
  decide +kernel
def t36897 : CertTree := (.branch false t68565 [(2,t68566),(3,t68567),(5,t68568),(6,t68569)])
theorem t36897_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,0,7,4,6] [] [] t36897 = true := by
  dsimp only [t36897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68565_ok,t68566_ok,t68567_ok,t68568_ok,t68569_ok]
  decide +kernel
def t36896 : CertTree := (.branch false t68560 [(2,t68561),(3,t68562),(5,t68563),(7,t68564)])
theorem t36896_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,7,0,4,6] [] [] t36896 = true := by
  dsimp only [t36896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68560_ok,t68561_ok,t68562_ok,t68563_ok,t68564_ok]
  decide +kernel
def t36895 : CertTree := (.advance 4 6 t68559)
theorem t36895_ok : checkTreeNode 11 72 8 [2,3,0,0,1,7,0,0,4,6] [] [] t36895 = true := by
  dsimp only [t36895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68559_ok]
  decide +kernel
def t36894 : CertTree := (.advance 3 5 t68558)
theorem t36894_ok : checkTreeNode 11 72 8 [2,3,0,7,1,0,0,0,4,6] [] [] t36894 = true := by
  dsimp only [t36894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68558_ok]
  decide +kernel
def t36893 : CertTree := (.conflictDup 1 3 8 10)
theorem t36893_ok : checkTreeNode 11 72 8 [2,3,7,0,1,0,0,0,4,6] [] [] t36893 = true := by
  decide +kernel
def t36892 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t36892_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,0,0,4,6] [7] [] t36892 = true := by
  decide +kernel
def t17181 : CertTree := (.advance 3 5 t36904)
theorem t17181_ok : checkTreeNode 11 72 7 [2,3,0,6,1,0,0,0,0,4] [] [] t17181 = true := by
  dsimp only [t17181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36904_ok]
  decide +kernel
def t17180 : CertTree := (.branch false t36898 [(3,t36899),(5,t36900),(6,t36901),(7,t36902),(8,t36903)])
theorem t17180_ok : checkTreeNode 11 72 7 [2,3,6,0,1,0,0,0,0,4] [] [] t17180 = true := by
  dsimp only [t17180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36898_ok,t36899_ok,t36900_ok,t36901_ok,t36902_ok,t36903_ok]
  decide +kernel
def t17179 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t17179_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,0,0,0,4] [6] [] t17179 = true := by
  decide +kernel
def t17178 : CertTree := (.branch false t36892 [(2,t36893),(3,t36894),(5,t36895),(6,t36896),(7,t36897)])
theorem t17178_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,0,0,4,6] [] [] t17178 = true := by
  dsimp only [t17178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36892_ok,t36893_ok,t36894_ok,t36895_ok,t36896_ok,t36897_ok]
  decide +kernel
end Pure11L72
