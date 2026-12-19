import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205290 : CertTree := (.conflictDup 2 4 7 9)
theorem t205290_ok : checkTreeNode 12 85 15 [1,9,8,12,3,0,4,14,6,5,2] [] [] t205290 = true := by
  decide +kernel
def t205289 : CertTree := (.conflictDup 0 3 5 7)
theorem t205289_ok : checkTreeNode 12 85 15 [1,9,8,12,3,14,4,0,6,5,2] [] [] t205289 = true := by
  decide +kernel
def t205288 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205288_ok : checkTreeNode 12 85 15 [1,9,8,12,3,0,4,0,6,5,2] [14] [] t205288 = true := by
  decide +kernel
def t205287 : CertTree := (.conflictDup 2 5 7 10)
theorem t205287_ok : checkTreeNode 12 85 15 [1,8,10,12,3,0,4,14,6,5,2] [] [] t205287 = true := by
  decide +kernel
def t205286 : CertTree := (.conflictDup 1 3 5 7)
theorem t205286_ok : checkTreeNode 12 85 15 [1,8,10,12,3,14,4,0,6,5,2] [] [] t205286 = true := by
  decide +kernel
def t205285 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205285_ok : checkTreeNode 12 85 15 [1,8,10,12,3,0,4,0,6,5,2] [14] [] t205285 = true := by
  decide +kernel
def t205284 : CertTree := (.conflictDup 0 4 7 11)
theorem t205284_ok : checkTreeNode 12 85 15 [1,10,12,6,3,0,4,14,8,5,2] [] [] t205284 = true := by
  decide +kernel
def t205283 : CertTree := (.conflictDup 2 4 5 7)
theorem t205283_ok : checkTreeNode 12 85 15 [1,10,12,6,3,14,4,0,8,5,2] [] [] t205283 = true := by
  decide +kernel
def t205282 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205282_ok : checkTreeNode 12 85 15 [1,10,12,6,3,0,4,0,8,5,2] [14] [] t205282 = true := by
  decide +kernel
def t205281 : CertTree := (.conflictDup 2 4 7 9)
theorem t205281_ok : checkTreeNode 12 85 15 [1,9,7,12,3,0,4,14,5,6,2] [] [] t205281 = true := by
  decide +kernel
def t205280 : CertTree := (.conflictDup 0 3 4 6)
theorem t205280_ok : checkTreeNode 12 85 15 [1,9,7,12,3,14,4,0,5,6,2] [] [] t205280 = true := by
  decide +kernel
def t205279 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205279_ok : checkTreeNode 12 85 15 [1,9,7,12,3,0,4,0,5,6,2] [14] [] t205279 = true := by
  decide +kernel
def t194690 : CertTree := (.branch false t205288 [(5,t205289),(7,t205290)])
theorem t194690_ok : checkTreeNode 12 85 14 [1,9,8,12,3,0,4,0,6,5,2] [] [] t194690 = true := by
  dsimp only [t194690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205288_ok,t205289_ok,t205290_ok]
  decide +kernel
def t194689 : CertTree := (.branch false t205285 [(5,t205286),(7,t205287)])
theorem t194689_ok : checkTreeNode 12 85 14 [1,8,10,12,3,0,4,0,6,5,2] [] [] t194689 = true := by
  dsimp only [t194689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205285_ok,t205286_ok,t205287_ok]
  decide +kernel
def t194688 : CertTree := (.conflictDup 0 3 8 11)
theorem t194688_ok : checkTreeNode 12 85 14 [1,8,11,12,3,0,4,6,13,5,2] [] [] t194688 = true := by
  decide +kernel
def t194687 : CertTree := (.conflictDup 2 4 5 8)
theorem t194687_ok : checkTreeNode 12 85 14 [1,8,11,12,3,13,4,6,0,5,2] [] [] t194687 = true := by
  decide +kernel
def t194686 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t194686_ok : checkTreeNode 12 85 14 [1,8,11,12,3,0,4,6,0,5,2] [13] [] t194686 = true := by
  decide +kernel
def t194685 : CertTree := (.branch false t205282 [(5,t205283),(7,t205284)])
theorem t194685_ok : checkTreeNode 12 85 14 [1,10,12,6,3,0,4,0,8,5,2] [] [] t194685 = true := by
  dsimp only [t194685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205282_ok,t205283_ok,t205284_ok]
  decide +kernel
def t194684 : CertTree := (.branch false t205279 [(5,t205280),(7,t205281)])
theorem t194684_ok : checkTreeNode 12 85 14 [1,9,7,12,3,0,4,0,5,6,2] [] [] t194684 = true := by
  dsimp only [t194684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205279_ok,t205280_ok,t205281_ok]
  decide +kernel
def t173243 : CertTree := (.conflictDup 0 3 7 9)
theorem t173243_ok : checkTreeNode 12 85 13 [1,9,8,0,3,0,4,12,6,5,2] [] [] t173243 = true := by
  decide +kernel
def t173242 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t173242_ok : checkTreeNode 12 85 13 [1,9,8,0,3,12,4,0,6,5,2] [] [] t173242 = true := by
  decide +kernel
def t173241 : CertTree := (.advance 8 11 t194690)
theorem t173241_ok : checkTreeNode 12 85 13 [1,9,8,12,3,0,4,0,6,5,2] [] [] t173241 = true := by
  dsimp only [t173241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194690_ok]
  decide +kernel
def t173240 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t173240_ok : checkTreeNode 12 85 13 [1,9,8,0,3,0,4,0,6,5,2] [12] [] t173240 = true := by
  decide +kernel
def t173239 : CertTree := (.conflictDup 1 3 7 9)
theorem t173239_ok : checkTreeNode 12 85 13 [1,8,10,0,3,0,4,12,6,5,2] [] [] t173239 = true := by
  decide +kernel
def t173238 : CertTree := (.conflictDup 0 3 4 7)
theorem t173238_ok : checkTreeNode 12 85 13 [1,8,10,0,3,12,4,0,6,5,2] [] [] t173238 = true := by
  decide +kernel
def t173237 : CertTree := (.advance 8 11 t194689)
theorem t173237_ok : checkTreeNode 12 85 13 [1,8,10,12,3,0,4,0,6,5,2] [] [] t173237 = true := by
  dsimp only [t173237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194689_ok]
  decide +kernel
def t173236 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t173236_ok : checkTreeNode 12 85 13 [1,8,10,0,3,0,4,0,6,5,2] [12] [] t173236 = true := by
  decide +kernel
def t173235 : CertTree := (.conflictDup 4 7 7 9)
theorem t173235_ok : checkTreeNode 12 85 13 [1,8,0,0,3,11,4,6,12,5,2] [] [] t173235 = true := by
  decide +kernel
def t173234 : CertTree := (.conflictDup 3 5 5 7)
theorem t173234_ok : checkTreeNode 12 85 13 [1,8,0,12,3,11,4,6,0,5,2] [] [] t173234 = true := by
  decide +kernel
def t173233 : CertTree := (.conflictDup 0 3 5 8)
theorem t173233_ok : checkTreeNode 12 85 13 [1,8,12,0,3,11,4,6,0,5,2] [] [] t173233 = true := by
  decide +kernel
def t173232 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173232_ok : checkTreeNode 12 85 13 [1,8,0,0,3,11,4,6,0,5,2] [12] [] t173232 = true := by
  decide +kernel
def t173231 : CertTree := (.conflictDup 1 3 8 11)
theorem t173231_ok : checkTreeNode 12 85 13 [1,8,11,0,3,0,4,6,12,5,2] [] [] t173231 = true := by
  decide +kernel
def t173230 : CertTree := (.conflictDup 1 3 4 7)
theorem t173230_ok : checkTreeNode 12 85 13 [1,8,11,0,3,12,4,6,0,5,2] [] [] t173230 = true := by
  decide +kernel
def t173229 : CertTree := (.branch false t194686 [(5,t194687),(8,t194688)])
theorem t173229_ok : checkTreeNode 12 85 13 [1,8,11,12,3,0,4,6,0,5,2] [] [] t173229 = true := by
  dsimp only [t173229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194686_ok,t194687_ok,t194688_ok]
  decide +kernel
def t173228 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t173228_ok : checkTreeNode 12 85 13 [1,8,11,0,3,0,4,6,0,5,2] [12] [] t173228 = true := by
  decide +kernel
def t173227 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t173227_ok : checkTreeNode 12 85 13 [1,10,0,6,3,0,4,12,8,5,2] [] [] t173227 = true := by
  decide +kernel
def t173226 : CertTree := (.conflictDup 4 6 8 11)
theorem t173226_ok : checkTreeNode 12 85 13 [1,10,0,6,3,12,4,0,8,5,2] [] [] t173226 = true := by
  decide +kernel
def t173225 : CertTree := (.advance 8 10 t194685)
theorem t173225_ok : checkTreeNode 12 85 13 [1,10,12,6,3,0,4,0,8,5,2] [] [] t173225 = true := by
  dsimp only [t173225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194685_ok]
  decide +kernel
def t173224 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t173224_ok : checkTreeNode 12 85 13 [1,10,0,6,3,0,4,0,8,5,2] [12] [] t173224 = true := by
  decide +kernel
def t173223 : CertTree := (.conflictDup 0 3 7 9)
theorem t173223_ok : checkTreeNode 12 85 13 [1,9,7,0,3,0,4,12,5,6,2] [] [] t173223 = true := by
  decide +kernel
def t173222 : CertTree := (.conflictDup 1 3 5 7)
theorem t173222_ok : checkTreeNode 12 85 13 [1,9,7,0,3,12,4,0,5,6,2] [] [] t173222 = true := by
  decide +kernel
def t173221 : CertTree := (.advance 8 11 t194684)
theorem t173221_ok : checkTreeNode 12 85 13 [1,9,7,12,3,0,4,0,5,6,2] [] [] t173221 = true := by
  dsimp only [t173221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194684_ok]
  decide +kernel
def t173220 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t173220_ok : checkTreeNode 12 85 13 [1,9,7,0,3,0,4,0,5,6,2] [12] [] t173220 = true := by
  decide +kernel
def t139046 : CertTree := (.branch false t173240 [(3,t173241),(5,t173242),(7,t173243)])
theorem t139046_ok : checkTreeNode 12 85 12 [1,9,8,0,3,0,4,0,6,5,2] [] [] t139046 = true := by
  dsimp only [t139046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173240_ok,t173241_ok,t173242_ok,t173243_ok]
  decide +kernel
def t139045 : CertTree := (.branch false t173236 [(3,t173237),(5,t173238),(7,t173239)])
theorem t139045_ok : checkTreeNode 12 85 12 [1,8,10,0,3,0,4,0,6,5,2] [] [] t139045 = true := by
  dsimp only [t139045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173236_ok,t173237_ok,t173238_ok,t173239_ok]
  decide +kernel
def t139044 : CertTree := (.dual 10000 [(345,p 0x890628d34518828c2),(345,p 0x890628d2c518828c2),(689,p 0x890628d2c318818c2)] [])
theorem t139044_ok : checkTreeNode 12 85 12 [1,8,0,0,3,0,4,6,11,5,2] [] [] t139044 = true := by
  decide +kernel
def t139043 : CertTree := (.branch false t173232 [(2,t173233),(3,t173234),(8,t173235)])
theorem t139043_ok : checkTreeNode 12 85 12 [1,8,0,0,3,11,4,6,0,5,2] [] [] t139043 = true := by
  dsimp only [t139043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173232_ok,t173233_ok,t173234_ok,t173235_ok]
  decide +kernel
def t139042 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t139042_ok : checkTreeNode 12 85 12 [1,8,0,11,3,0,4,6,0,5,2] [] [] t139042 = true := by
  decide +kernel
def t139041 : CertTree := (.branch false t173228 [(3,t173229),(5,t173230),(8,t173231)])
theorem t139041_ok : checkTreeNode 12 85 12 [1,8,11,0,3,0,4,6,0,5,2] [] [] t139041 = true := by
  dsimp only [t139041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173228_ok,t173229_ok,t173230_ok,t173231_ok]
  decide +kernel
def t139040 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t139040_ok : checkTreeNode 12 85 12 [1,8,0,0,3,0,4,6,0,5,2] [11] [] t139040 = true := by
  decide +kernel
def t139039 : CertTree := (.branch false t173224 [(2,t173225),(5,t173226),(7,t173227)])
theorem t139039_ok : checkTreeNode 12 85 12 [1,10,0,6,3,0,4,0,8,5,2] [] [] t139039 = true := by
  dsimp only [t139039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173224_ok,t173225_ok,t173226_ok,t173227_ok]
  decide +kernel
def t139038 : CertTree := (.conflictDup 0 3 8 10)
theorem t139038_ok : checkTreeNode 12 85 12 [1,9,6,0,3,0,4,8,11,5,2] [] [] t139038 = true := by
  decide +kernel
def t139037 : CertTree := (.conflictDup 1 3 5 7)
theorem t139037_ok : checkTreeNode 12 85 12 [1,9,6,0,3,11,4,8,0,5,2] [] [] t139037 = true := by
  decide +kernel
def t139036 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t139036_ok : checkTreeNode 12 85 12 [1,9,6,11,3,0,4,8,0,5,2] [] [] t139036 = true := by
  decide +kernel
def t139035 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t139035_ok : checkTreeNode 12 85 12 [1,9,6,0,3,0,4,8,0,5,2] [11] [] t139035 = true := by
  decide +kernel
def t139034 : CertTree := (.branch false t173220 [(3,t173221),(5,t173222),(7,t173223)])
theorem t139034_ok : checkTreeNode 12 85 12 [1,9,7,0,3,0,4,0,5,6,2] [] [] t139034 = true := by
  dsimp only [t139034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173220_ok,t173221_ok,t173222_ok,t173223_ok]
  decide +kernel
def t139033 : CertTree := (.conflictDup 6 8 8 10)
theorem t139033_ok : checkTreeNode 12 85 12 [1,7,0,6,3,0,4,11,5,10,2] [] [] t139033 = true := by
  decide +kernel
def t139032 : CertTree := (.conflictDup 5 7 8 10)
theorem t139032_ok : checkTreeNode 12 85 12 [1,7,0,6,3,11,4,0,5,10,2] [] [] t139032 = true := by
  decide +kernel
def t139031 : CertTree := (.conflictDup 2 4 8 11)
theorem t139031_ok : checkTreeNode 12 85 12 [1,7,11,6,3,0,4,0,5,10,2] [] [] t139031 = true := by
  decide +kernel
def t139030 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t139030_ok : checkTreeNode 12 85 12 [1,7,0,6,3,0,4,0,5,10,2] [11] [] t139030 = true := by
  decide +kernel
def t139029 : CertTree := (.conflictDup 6 8 8 11)
theorem t139029_ok : checkTreeNode 12 85 12 [1,6,0,9,3,0,4,11,5,8,2] [] [] t139029 = true := by
  decide +kernel
def t139028 : CertTree := (.conflictDup 5 7 8 11)
theorem t139028_ok : checkTreeNode 12 85 12 [1,6,0,9,3,11,4,0,5,8,2] [] [] t139028 = true := by
  decide +kernel
def t139027 : CertTree := (.dual 6 [(1,p 0x2e4a0e3c73143988)] [])
theorem t139027_ok : checkTreeNode 12 85 12 [1,6,11,9,3,0,4,0,5,8,2] [] [] t139027 = true := by
  decide +kernel
def t139026 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t139026_ok : checkTreeNode 12 85 12 [1,6,0,9,3,0,4,0,5,8,2] [11] [] t139026 = true := by
  decide +kernel
def t100295 : CertTree := (.conflictDup 2 5 6 9)
theorem t100295_ok : checkTreeNode 12 85 11 [1,0,8,9,3,0,4,10,6,5,2] [] [] t100295 = true := by
  decide +kernel
def t100294 : CertTree := (.conflictDup 4 6 8 11)
theorem t100294_ok : checkTreeNode 12 85 11 [1,0,8,9,3,10,4,0,6,5,2] [] [] t100294 = true := by
  decide +kernel
def t100293 : CertTree := (.conflictDup 0 2 8 10)
theorem t100293_ok : checkTreeNode 12 85 11 [1,10,8,9,3,0,4,0,6,5,2] [] [] t100293 = true := by
  decide +kernel
def t100292 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t100292_ok : checkTreeNode 12 85 11 [1,0,8,9,3,0,4,0,6,5,2] [10] [] t100292 = true := by
  decide +kernel
def t100291 : CertTree := (.advance 8 10 t139046)
theorem t100291_ok : checkTreeNode 12 85 11 [1,9,8,0,3,0,4,0,6,5,2] [] [] t100291 = true := by
  dsimp only [t100291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139046_ok]
  decide +kernel
def t100290 : CertTree := (.dual 7 [(1,p 0x890628d2c418820c2)] [])
theorem t100290_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,4,10,6,5,2] [] [] t100290 = true := by
  decide +kernel
def t100289 : CertTree := (.conflictDup 4 6 8 11)
theorem t100289_ok : checkTreeNode 12 85 11 [1,8,0,0,3,10,4,0,6,5,2] [] [] t100289 = true := by
  decide +kernel
def t100288 : CertTree := (.conflictDup 3 5 8 11)
theorem t100288_ok : checkTreeNode 12 85 11 [1,8,0,10,3,0,4,0,6,5,2] [] [] t100288 = true := by
  decide +kernel
def t100287 : CertTree := (.advance 8 10 t139045)
theorem t100287_ok : checkTreeNode 12 85 11 [1,8,10,0,3,0,4,0,6,5,2] [] [] t100287 = true := by
  dsimp only [t100287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139045_ok]
  decide +kernel
def t100286 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t100286_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,4,0,6,5,2] [10] [] t100286 = true := by
  decide +kernel
def t100285 : CertTree := (.branch false t139040 [(2,t139041),(3,t139042),(5,t139043),(8,t139044)])
theorem t100285_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,4,6,0,5,2] [] [] t100285 = true := by
  dsimp only [t100285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139040_ok,t139041_ok,t139042_ok,t139043_ok,t139044_ok]
  decide +kernel
def t100284 : CertTree := (.dual 10003 [(526,p 0x99062883106962882),(527,p 0x89062873105962882)] [])
theorem t100284_ok : checkTreeNode 12 85 11 [1,0,0,6,3,0,4,10,8,5,2] [] [] t100284 = true := by
  decide +kernel
def t100283 : CertTree := (.conflictDup 4 6 8 10)
theorem t100283_ok : checkTreeNode 12 85 11 [1,0,0,6,3,10,4,0,8,5,2] [] [] t100283 = true := by
  decide +kernel
def t100282 : CertTree := (.dual 9 [(1,p 0x2e5a0e44731439881cc3162882)] [])
theorem t100282_ok : checkTreeNode 12 85 11 [1,0,10,6,3,0,4,0,8,5,2] [] [] t100282 = true := by
  decide +kernel
def t100281 : CertTree := (.advance 0 2 t139039)
theorem t100281_ok : checkTreeNode 12 85 11 [1,10,0,6,3,0,4,0,8,5,2] [] [] t100281 = true := by
  dsimp only [t100281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139039_ok]
  decide +kernel
def t100280 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t100280_ok : checkTreeNode 12 85 11 [1,0,0,6,3,0,4,0,8,5,2] [10] [] t100280 = true := by
  decide +kernel
def t100279 : CertTree := (.branch false t139035 [(3,t139036),(5,t139037),(8,t139038)])
theorem t100279_ok : checkTreeNode 12 85 11 [1,9,6,0,3,0,4,8,0,5,2] [] [] t100279 = true := by
  dsimp only [t100279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139035_ok,t139036_ok,t139037_ok,t139038_ok]
  decide +kernel
def t100278 : CertTree := (.conflictDup 0 3 8 10)
theorem t100278_ok : checkTreeNode 12 85 11 [1,8,6,0,3,0,4,0,10,5,2] [] [] t100278 = true := by
  decide +kernel
def t100277 : CertTree := (.conflictDup 1 3 6 8)
theorem t100277_ok : checkTreeNode 12 85 11 [1,8,6,0,3,0,4,10,0,5,2] [] [] t100277 = true := by
  decide +kernel
def t100276 : CertTree := (.conflictDup 1 3 5 7)
theorem t100276_ok : checkTreeNode 12 85 11 [1,8,6,0,3,10,4,0,0,5,2] [] [] t100276 = true := by
  decide +kernel
def t100275 : CertTree := (.dual 13 [(1,p 0x175cb41c89062873103186),(1,p 0x5d321071e398a)] [])
theorem t100275_ok : checkTreeNode 12 85 11 [1,8,6,10,3,0,4,0,0,5,2] [] [] t100275 = true := by
  decide +kernel
def t100274 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t100274_ok : checkTreeNode 12 85 11 [1,8,6,0,3,0,4,0,0,5,2] [10] [] t100274 = true := by
  decide +kernel
def t100273 : CertTree := (.advance 8 10 t139034)
theorem t100273_ok : checkTreeNode 12 85 11 [1,9,7,0,3,0,4,0,5,6,2] [] [] t100273 = true := by
  dsimp only [t100273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139034_ok]
  decide +kernel
def t100272 : CertTree := (.branch false t139030 [(2,t139031),(5,t139032),(7,t139033)])
theorem t100272_ok : checkTreeNode 12 85 11 [1,7,0,6,3,0,4,0,5,10,2] [] [] t100272 = true := by
  dsimp only [t100272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139030_ok,t139031_ok,t139032_ok,t139033_ok]
  decide +kernel
def t100271 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t100271_ok : checkTreeNode 12 85 11 [1,7,0,6,3,0,4,10,5,0,2] [] [] t100271 = true := by
  decide +kernel
def t100270 : CertTree := (.dual 10000 [(286,p 0xb96a4972d0712830941442083c718838c2),(571,p 0x5cb524b968389418420a34518828c2)] [])
theorem t100270_ok : checkTreeNode 12 85 11 [1,7,0,6,3,10,4,0,5,0,2] [] [] t100270 = true := by
  decide +kernel
def t100269 : CertTree := (.dual 8 [(1,p 0x172d492e520e4473143988),(1,p 0xa528318c)] [])
theorem t100269_ok : checkTreeNode 12 85 11 [1,7,10,6,3,0,4,0,5,0,2] [] [] t100269 = true := by
  decide +kernel
def t100268 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t100268_ok : checkTreeNode 12 85 11 [1,7,0,6,3,0,4,0,5,0,2] [10] [] t100268 = true := by
  decide +kernel
def t100267 : CertTree := (.branch false t139026 [(2,t139027),(5,t139028),(7,t139029)])
theorem t100267_ok : checkTreeNode 12 85 11 [1,6,0,9,3,0,4,0,5,8,2] [] [] t100267 = true := by
  dsimp only [t100267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139026_ok,t139027_ok,t139028_ok,t139029_ok]
  decide +kernel
def t100266 : CertTree := (.conflictDup 4 6 9 11)
theorem t100266_ok : checkTreeNode 12 85 11 [1,6,8,0,3,9,4,0,5,10,2] [] [] t100266 = true := by
  decide +kernel
def t100265 : CertTree := (.conflictDup 0 3 7 9)
theorem t100265_ok : checkTreeNode 12 85 11 [1,6,8,0,3,9,4,10,5,0,2] [] [] t100265 = true := by
  decide +kernel
def t100264 : CertTree := (.conflictDup 3 5 5 7)
theorem t100264_ok : checkTreeNode 12 85 11 [1,6,8,10,3,9,4,0,5,0,2] [] [] t100264 = true := by
  decide +kernel
def t100263 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t100263_ok : checkTreeNode 12 85 11 [1,6,8,0,3,9,4,0,5,0,2] [10] [] t100263 = true := by
  decide +kernel
def t62401 : CertTree := (.conflictDup 6 8 8 11)
theorem t62401_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,4,9,6,5,2] [] [] t62401 = true := by
  decide +kernel
def t62400 : CertTree := (.conflictDup 5 7 8 11)
theorem t62400_ok : checkTreeNode 12 85 10 [1,0,8,0,3,9,4,0,6,5,2] [] [] t62400 = true := by
  decide +kernel
def t62399 : CertTree := (.branch false t100292 [(1,t100293),(5,t100294),(7,t100295)])
theorem t62399_ok : checkTreeNode 12 85 10 [1,0,8,9,3,0,4,0,6,5,2] [] [] t62399 = true := by
  dsimp only [t62399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100292_ok,t100293_ok,t100294_ok,t100295_ok]
  decide +kernel
def t62398 : CertTree := (.advance 0 2 t100291)
theorem t62398_ok : checkTreeNode 12 85 10 [1,9,8,0,3,0,4,0,6,5,2] [] [] t62398 = true := by
  dsimp only [t62398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100291_ok]
  decide +kernel
def t62397 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62397_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,4,0,6,5,2] [9] [] t62397 = true := by
  decide +kernel
def t62396 : CertTree := (.branch false t100286 [(2,t100287),(3,t100288),(5,t100289),(7,t100290)])
theorem t62396_ok : checkTreeNode 12 85 10 [1,8,0,0,3,0,4,0,6,5,2] [] [] t62396 = true := by
  dsimp only [t62396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100286_ok,t100287_ok,t100288_ok,t100289_ok,t100290_ok]
  decide +kernel
def t62395 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62395_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,4,6,9,5,2] [] [] t62395 = true := by
  decide +kernel
def t62394 : CertTree := (.dual 100 [(3,p 0x5cb4a05a4e2d2616929120831e3882),(3,p 0x5cb4a05a4e2d2616928f1c83162882),(10,p 0x4a5210840e1882)] [])
theorem t62394_ok : checkTreeNode 12 85 10 [1,0,8,0,3,9,4,6,0,5,2] [] [] t62394 = true := by
  decide +kernel
def t62393 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162882)] [])
theorem t62393_ok : checkTreeNode 12 85 10 [1,0,8,9,3,0,4,6,0,5,2] [] [] t62393 = true := by
  decide +kernel
def t62392 : CertTree := (.conflictDup 0 2 6 8)
theorem t62392_ok : checkTreeNode 12 85 10 [1,9,8,0,3,0,4,6,0,5,2] [] [] t62392 = true := by
  decide +kernel
def t62391 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62391_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,4,6,0,5,2] [9] [] t62391 = true := by
  decide +kernel
def t62390 : CertTree := (.advance 6 8 t100285)
theorem t62390_ok : checkTreeNode 12 85 10 [1,8,0,0,3,0,4,6,0,5,2] [] [] t62390 = true := by
  dsimp only [t62390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100285_ok]
  decide +kernel
def t62389 : CertTree := (.branch false t100280 [(1,t100281),(2,t100282),(5,t100283),(7,t100284)])
theorem t62389_ok : checkTreeNode 12 85 10 [1,0,0,6,3,0,4,0,8,5,2] [] [] t62389 = true := by
  dsimp only [t62389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100280_ok,t100281_ok,t100282_ok,t100283_ok,t100284_ok]
  decide +kernel
def t62388 : CertTree := (.conflictDup 6 8 8 10)
theorem t62388_ok : checkTreeNode 12 85 10 [1,0,6,0,3,0,4,9,8,5,2] [] [] t62388 = true := by
  decide +kernel
def t62387 : CertTree := (.conflictDup 5 7 8 10)
theorem t62387_ok : checkTreeNode 12 85 10 [1,0,6,0,3,9,4,0,8,5,2] [] [] t62387 = true := by
  decide +kernel
def t62386 : CertTree := (.conflictDup 2 4 8 11)
theorem t62386_ok : checkTreeNode 12 85 10 [1,0,6,9,3,0,4,0,8,5,2] [] [] t62386 = true := by
  decide +kernel
def t62385 : CertTree := (.conflictDup 1 3 8 11)
theorem t62385_ok : checkTreeNode 12 85 10 [1,9,6,0,3,0,4,0,8,5,2] [] [] t62385 = true := by
  decide +kernel
def t62384 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62384_ok : checkTreeNode 12 85 10 [1,0,6,0,3,0,4,0,8,5,2] [9] [] t62384 = true := by
  decide +kernel
def t62383 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t62383_ok : checkTreeNode 12 85 10 [1,0,6,0,3,0,4,8,9,5,2] [] [] t62383 = true := by
  decide +kernel
def t62382 : CertTree := (.conflictDup 4 6 6 8)
theorem t62382_ok : checkTreeNode 12 85 10 [1,0,6,0,3,9,4,8,0,5,2] [] [] t62382 = true := by
  decide +kernel
def t62381 : CertTree := (.conflictDup 3 5 6 8)
theorem t62381_ok : checkTreeNode 12 85 10 [1,0,6,9,3,0,4,8,0,5,2] [] [] t62381 = true := by
  decide +kernel
def t62380 : CertTree := (.advance 0 2 t100279)
theorem t62380_ok : checkTreeNode 12 85 10 [1,9,6,0,3,0,4,8,0,5,2] [] [] t62380 = true := by
  dsimp only [t62380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100279_ok]
  decide +kernel
def t62379 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t62379_ok : checkTreeNode 12 85 10 [1,0,6,0,3,0,4,8,0,5,2] [9] [] t62379 = true := by
  decide +kernel
def t62378 : CertTree := (.dual 10005 [(417,p 0x2e5a0e2d061682911c831a3082),(833,p 0x890838b10830e1882),(625,p 0x22420e14840e1882)] [])
theorem t62378_ok : checkTreeNode 12 85 10 [1,0,6,0,3,8,4,0,9,5,2] [] [] t62378 = true := by
  decide +kernel
def t62377 : CertTree := (.dual 100 [(3,p 0x5cb4a05a4e2d2616929120831e3882),(3,p 0x5cb4a05a4e2d2616928f1c83162882),(10,p 0x4a5210840e1882)] [])
theorem t62377_ok : checkTreeNode 12 85 10 [1,0,6,0,3,8,4,9,0,5,2] [] [] t62377 = true := by
  decide +kernel
def t62376 : CertTree := (.conflictDup 3 5 5 7)
theorem t62376_ok : checkTreeNode 12 85 10 [1,0,6,9,3,8,4,0,0,5,2] [] [] t62376 = true := by
  decide +kernel
def t62375 : CertTree := (.conflictDup 1 3 4 7)
theorem t62375_ok : checkTreeNode 12 85 10 [1,9,6,0,3,8,4,0,0,5,2] [] [] t62375 = true := by
  decide +kernel
def t62374 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t62374_ok : checkTreeNode 12 85 10 [1,0,6,0,3,8,4,0,0,5,2] [9] [] t62374 = true := by
  decide +kernel
def t62373 : CertTree := (.branch false t100274 [(3,t100275),(5,t100276),(7,t100277),(8,t100278)])
theorem t62373_ok : checkTreeNode 12 85 10 [1,8,6,0,3,0,4,0,0,5,2] [] [] t62373 = true := by
  dsimp only [t62373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100274_ok,t100275_ok,t100276_ok,t100277_ok,t100278_ok]
  decide +kernel
def t62372 : CertTree := (.conflictDup 6 8 8 11)
theorem t62372_ok : checkTreeNode 12 85 10 [1,0,0,7,3,0,4,9,5,6,2] [] [] t62372 = true := by
  decide +kernel
def t62371 : CertTree := (.conflictDup 5 7 8 11)
theorem t62371_ok : checkTreeNode 12 85 10 [1,0,0,7,3,9,4,0,5,6,2] [] [] t62371 = true := by
  decide +kernel
def t62370 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t62370_ok : checkTreeNode 12 85 10 [1,0,9,7,3,0,4,0,5,6,2] [] [] t62370 = true := by
  decide +kernel
def t62369 : CertTree := (.conflictDup 0 2 3 5)
theorem t62369_ok : checkTreeNode 12 85 10 [1,9,0,7,3,0,4,0,5,6,2] [] [] t62369 = true := by
  decide +kernel
def t62368 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t62368_ok : checkTreeNode 12 85 10 [1,0,0,7,3,0,4,0,5,6,2] [9] [] t62368 = true := by
  decide +kernel
def t62367 : CertTree := (.conflictDup 6 8 8 11)
theorem t62367_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,4,9,5,6,2] [] [] t62367 = true := by
  decide +kernel
def t62366 : CertTree := (.conflictDup 5 7 8 11)
theorem t62366_ok : checkTreeNode 12 85 10 [1,0,7,0,3,9,4,0,5,6,2] [] [] t62366 = true := by
  decide +kernel
def t62365 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t62365_ok : checkTreeNode 12 85 10 [1,0,7,9,3,0,4,0,5,6,2] [] [] t62365 = true := by
  decide +kernel
def t62364 : CertTree := (.advance 0 2 t100273)
theorem t62364_ok : checkTreeNode 12 85 10 [1,9,7,0,3,0,4,0,5,6,2] [] [] t62364 = true := by
  dsimp only [t62364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100273_ok]
  decide +kernel
def t62363 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t62363_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,4,0,5,6,2] [9] [] t62363 = true := by
  decide +kernel
def t62362 : CertTree := (.branch false t100268 [(2,t100269),(5,t100270),(7,t100271),(9,t100272)])
theorem t62362_ok : checkTreeNode 12 85 10 [1,7,0,6,3,0,4,0,5,0,2] [] [] t62362 = true := by
  dsimp only [t62362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100268_ok,t100269_ok,t100270_ok,t100271_ok,t100272_ok]
  decide +kernel
def t62361 : CertTree := (.conflictDup 0 3 8 10)
theorem t62361_ok : checkTreeNode 12 85 10 [1,7,6,0,3,0,4,0,5,9,2] [] [] t62361 = true := by
  decide +kernel
def t62360 : CertTree := (.conflictDup 0 3 7 9)
theorem t62360_ok : checkTreeNode 12 85 10 [1,7,6,0,3,0,4,9,5,0,2] [] [] t62360 = true := by
  decide +kernel
def t62359 : CertTree := (.conflictDup 1 3 5 7)
theorem t62359_ok : checkTreeNode 12 85 10 [1,7,6,0,3,9,4,0,5,0,2] [] [] t62359 = true := by
  decide +kernel
def t62358 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t62358_ok : checkTreeNode 12 85 10 [1,7,6,9,3,0,4,0,5,0,2] [] [] t62358 = true := by
  decide +kernel
def t62357 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62357_ok : checkTreeNode 12 85 10 [1,7,6,0,3,0,4,0,5,0,2] [9] [] t62357 = true := by
  decide +kernel
def t62356 : CertTree := (.conflictDup 6 8 8 10)
theorem t62356_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,4,9,5,8,2] [] [] t62356 = true := by
  decide +kernel
def t62355 : CertTree := (.conflictDup 5 7 8 10)
theorem t62355_ok : checkTreeNode 12 85 10 [1,6,0,0,3,9,4,0,5,8,2] [] [] t62355 = true := by
  decide +kernel
def t62354 : CertTree := (.advance 9 11 t100267)
theorem t62354_ok : checkTreeNode 12 85 10 [1,6,0,9,3,0,4,0,5,8,2] [] [] t62354 = true := by
  dsimp only [t62354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100267_ok]
  decide +kernel
def t62353 : CertTree := (.conflictDup 1 3 8 11)
theorem t62353_ok : checkTreeNode 12 85 10 [1,6,9,0,3,0,4,0,5,8,2] [] [] t62353 = true := by
  decide +kernel
def t62352 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t62352_ok : checkTreeNode 12 85 10 [1,6,0,0,3,0,4,0,5,8,2] [9] [] t62352 = true := by
  decide +kernel
def t62351 : CertTree := (.conflictDup 4 6 9 11)
theorem t62351_ok : checkTreeNode 12 85 10 [1,6,0,0,3,8,4,0,5,9,2] [] [] t62351 = true := by
  decide +kernel
def t62350 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t62350_ok : checkTreeNode 12 85 10 [1,6,0,0,3,8,4,9,5,0,2] [] [] t62350 = true := by
  decide +kernel
def t62349 : CertTree := (.conflictDup 3 5 5 7)
theorem t62349_ok : checkTreeNode 12 85 10 [1,6,0,9,3,8,4,0,5,0,2] [] [] t62349 = true := by
  decide +kernel
def t62348 : CertTree := (.conflictDup 1 3 4 7)
theorem t62348_ok : checkTreeNode 12 85 10 [1,6,9,0,3,8,4,0,5,0,2] [] [] t62348 = true := by
  decide +kernel
def t62347 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t62347_ok : checkTreeNode 12 85 10 [1,6,0,0,3,8,4,0,5,0,2] [9] [] t62347 = true := by
  decide +kernel
def t62346 : CertTree := (.conflictDup 3 5 9 11)
theorem t62346_ok : checkTreeNode 12 85 10 [1,6,0,8,3,0,4,0,5,9,2] [] [] t62346 = true := by
  decide +kernel
def t62345 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t62345_ok : checkTreeNode 12 85 10 [1,6,0,8,3,0,4,9,5,0,2] [] [] t62345 = true := by
  decide +kernel
def t62344 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t62344_ok : checkTreeNode 12 85 10 [1,6,0,8,3,9,4,0,5,0,2] [] [] t62344 = true := by
  decide +kernel
def t62343 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t62343_ok : checkTreeNode 12 85 10 [1,6,9,8,3,0,4,0,5,0,2] [] [] t62343 = true := by
  decide +kernel
def t62342 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t62342_ok : checkTreeNode 12 85 10 [1,6,0,8,3,0,4,0,5,0,2] [9] [] t62342 = true := by
  decide +kernel
def t62341 : CertTree := (.conflictDup 1 3 8 10)
theorem t62341_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,4,0,5,9,2] [] [] t62341 = true := by
  decide +kernel
def t62340 : CertTree := (.conflictDup 1 3 7 9)
theorem t62340_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,4,9,5,0,2] [] [] t62340 = true := by
  decide +kernel
def t62339 : CertTree := (.branch false t100263 [(3,t100264),(7,t100265),(9,t100266)])
theorem t62339_ok : checkTreeNode 12 85 10 [1,6,8,0,3,9,4,0,5,0,2] [] [] t62339 = true := by
  dsimp only [t62339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100263_ok,t100264_ok,t100265_ok,t100266_ok]
  decide +kernel
def t62338 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t62338_ok : checkTreeNode 12 85 10 [1,6,8,9,3,0,4,0,5,0,2] [] [] t62338 = true := by
  decide +kernel
def t62337 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t62337_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,4,0,5,0,2] [9] [] t62337 = true := by
  decide +kernel
def t33208 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t33208_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,4,8,6,5,2] [] [] t33208 = true := by
  decide +kernel
def t33207 : CertTree := (.conflictDup 4 6 8 10)
theorem t33207_ok : checkTreeNode 12 85 9 [1,0,0,0,3,8,4,0,6,5,2] [] [] t33207 = true := by
  decide +kernel
def t33206 : CertTree := (.conflictDup 3 5 8 10)
theorem t33206_ok : checkTreeNode 12 85 9 [1,0,0,8,3,0,4,0,6,5,2] [] [] t33206 = true := by
  decide +kernel
def t33205 : CertTree := (.branch false t62397 [(1,t62398),(3,t62399),(5,t62400),(7,t62401)])
theorem t33205_ok : checkTreeNode 12 85 9 [1,0,8,0,3,0,4,0,6,5,2] [] [] t33205 = true := by
  dsimp only [t33205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62397_ok,t62398_ok,t62399_ok,t62400_ok,t62401_ok]
  decide +kernel
def t33204 : CertTree := (.advance 0 2 t62396)
theorem t33204_ok : checkTreeNode 12 85 9 [1,8,0,0,3,0,4,0,6,5,2] [] [] t33204 = true := by
  dsimp only [t33204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62396_ok]
  decide +kernel
def t33203 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t33203_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,4,0,6,5,2] [8] [] t33203 = true := by
  decide +kernel
def t33202 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t33202_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,4,6,8,5,2] [] [] t33202 = true := by
  decide +kernel
def t33201 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t33201_ok : checkTreeNode 12 85 9 [1,0,0,0,3,8,4,6,0,5,2] [] [] t33201 = true := by
  decide +kernel
def t33200 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t33200_ok : checkTreeNode 12 85 9 [1,0,0,8,3,0,4,6,0,5,2] [] [] t33200 = true := by
  decide +kernel
def t33199 : CertTree := (.branch false t62391 [(1,t62392),(3,t62393),(5,t62394),(8,t62395)])
theorem t33199_ok : checkTreeNode 12 85 9 [1,0,8,0,3,0,4,6,0,5,2] [] [] t33199 = true := by
  dsimp only [t33199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62391_ok,t62392_ok,t62393_ok,t62394_ok,t62395_ok]
  decide +kernel
def t33198 : CertTree := (.advance 0 2 t62390)
theorem t33198_ok : checkTreeNode 12 85 9 [1,8,0,0,3,0,4,6,0,5,2] [] [] t33198 = true := by
  dsimp only [t33198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62390_ok]
  decide +kernel
def t33197 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t33197_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,4,6,0,5,2] [8] [] t33197 = true := by
  decide +kernel
def t33196 : CertTree := (.advance 3 5 t62389)
theorem t33196_ok : checkTreeNode 12 85 9 [1,0,0,6,3,0,4,0,8,5,2] [] [] t33196 = true := by
  dsimp only [t33196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62389_ok]
  decide +kernel
def t33195 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t33195_ok : checkTreeNode 12 85 9 [1,0,0,6,3,0,4,8,0,5,2] [] [] t33195 = true := by
  decide +kernel
def t33194 : CertTree := (.dual 9998 [(403,p 0xbae5a0e290610828841079a3082),(242,p 0x2e99083884185922082),(1532,p 0x1744841c48a1082),(726,p 0x21080a1082)] [])
theorem t33194_ok : checkTreeNode 12 85 9 [1,0,0,6,3,8,4,0,0,5,2] [] [] t33194 = true := by
  decide +kernel
def t33193 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t33193_ok : checkTreeNode 12 85 9 [1,0,8,6,3,0,4,0,0,5,2] [] [] t33193 = true := by
  decide +kernel
def t33192 : CertTree := (.conflictDup 0 2 3 5)
theorem t33192_ok : checkTreeNode 12 85 9 [1,8,0,6,3,0,4,0,0,5,2] [] [] t33192 = true := by
  decide +kernel
def t33191 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t33191_ok : checkTreeNode 12 85 9 [1,0,0,6,3,0,4,0,0,5,2] [8] [] t33191 = true := by
  decide +kernel
def t33190 : CertTree := (.branch false t62384 [(1,t62385),(3,t62386),(5,t62387),(7,t62388)])
theorem t33190_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,4,0,8,5,2] [] [] t33190 = true := by
  dsimp only [t33190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62384_ok,t62385_ok,t62386_ok,t62387_ok,t62388_ok]
  decide +kernel
def t33189 : CertTree := (.branch false t62379 [(1,t62380),(3,t62381),(5,t62382),(8,t62383)])
theorem t33189_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,4,8,0,5,2] [] [] t33189 = true := by
  dsimp only [t33189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62379_ok,t62380_ok,t62381_ok,t62382_ok,t62383_ok]
  decide +kernel
def t33188 : CertTree := (.branch false t62374 [(1,t62375),(3,t62376),(7,t62377),(8,t62378)])
theorem t33188_ok : checkTreeNode 12 85 9 [1,0,6,0,3,8,4,0,0,5,2] [] [] t33188 = true := by
  dsimp only [t33188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62374_ok,t62375_ok,t62376_ok,t62377_ok,t62378_ok]
  decide +kernel
def t33187 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t33187_ok : checkTreeNode 12 85 9 [1,0,6,8,3,0,4,0,0,5,2] [] [] t33187 = true := by
  decide +kernel
def t33186 : CertTree := (.advance 0 2 t62373)
theorem t33186_ok : checkTreeNode 12 85 9 [1,8,6,0,3,0,4,0,0,5,2] [] [] t33186 = true := by
  dsimp only [t33186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62373_ok]
  decide +kernel
def t33185 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t33185_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,4,0,0,5,2] [8] [] t33185 = true := by
  decide +kernel
def t33184 : CertTree := (.branch false t62368 [(1,t62369),(2,t62370),(5,t62371),(7,t62372)])
theorem t33184_ok : checkTreeNode 12 85 9 [1,0,0,7,3,0,4,0,5,6,2] [] [] t33184 = true := by
  dsimp only [t33184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62368_ok,t62369_ok,t62370_ok,t62371_ok,t62372_ok]
  decide +kernel
def t33183 : CertTree := (.branch false t62363 [(1,t62364),(3,t62365),(5,t62366),(7,t62367)])
theorem t33183_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,4,0,5,6,2] [] [] t33183 = true := by
  dsimp only [t33183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62363_ok,t62364_ok,t62365_ok,t62366_ok,t62367_ok]
  decide +kernel
def t33182 : CertTree := (.advance 3 5 t62362)
theorem t33182_ok : checkTreeNode 12 85 9 [1,7,0,6,3,0,4,0,5,0,2] [] [] t33182 = true := by
  dsimp only [t33182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62362_ok]
  decide +kernel
def t33181 : CertTree := (.conflictDup 6 8 8 10)
theorem t33181_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,4,8,5,7,2] [] [] t33181 = true := by
  decide +kernel
def t33180 : CertTree := (.conflictDup 5 7 8 10)
theorem t33180_ok : checkTreeNode 12 85 9 [1,0,6,0,3,8,4,0,5,7,2] [] [] t33180 = true := by
  decide +kernel
def t33179 : CertTree := (.conflictDup 2 4 8 11)
theorem t33179_ok : checkTreeNode 12 85 9 [1,0,6,8,3,0,4,0,5,7,2] [] [] t33179 = true := by
  decide +kernel
def t33178 : CertTree := (.conflictDup 0 2 9 11)
theorem t33178_ok : checkTreeNode 12 85 9 [1,8,6,0,3,0,4,0,5,7,2] [] [] t33178 = true := by
  decide +kernel
def t33177 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t33177_ok : checkTreeNode 12 85 9 [1,0,6,0,3,0,4,0,5,7,2] [8] [] t33177 = true := by
  decide +kernel
def t33176 : CertTree := (.branch false t62357 [(3,t62358),(5,t62359),(7,t62360),(9,t62361)])
theorem t33176_ok : checkTreeNode 12 85 9 [1,7,6,0,3,0,4,0,5,0,2] [] [] t33176 = true := by
  dsimp only [t33176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62357_ok,t62358_ok,t62359_ok,t62360_ok,t62361_ok]
  decide +kernel
def t33175 : CertTree := (.branch false t62352 [(2,t62353),(3,t62354),(5,t62355),(7,t62356)])
theorem t33175_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,4,0,5,8,2] [] [] t33175 = true := by
  dsimp only [t33175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62352_ok,t62353_ok,t62354_ok,t62355_ok,t62356_ok]
  decide +kernel
def t33174 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c990628d2c518828c2),(1,p 0x172d4916a40b51c990628d2c418820c2)] [])
theorem t33174_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,4,8,5,0,2] [] [] t33174 = true := by
  decide +kernel
def t33173 : CertTree := (.branch false t62347 [(2,t62348),(3,t62349),(7,t62350),(9,t62351)])
theorem t33173_ok : checkTreeNode 12 85 9 [1,6,0,0,3,8,4,0,5,0,2] [] [] t33173 = true := by
  dsimp only [t33173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62347_ok,t62348_ok,t62349_ok,t62350_ok,t62351_ok]
  decide +kernel
def t33172 : CertTree := (.branch false t62342 [(2,t62343),(5,t62344),(7,t62345),(9,t62346)])
theorem t33172_ok : checkTreeNode 12 85 9 [1,6,0,8,3,0,4,0,5,0,2] [] [] t33172 = true := by
  dsimp only [t33172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62342_ok,t62343_ok,t62344_ok,t62345_ok,t62346_ok]
  decide +kernel
def t33171 : CertTree := (.branch false t62337 [(3,t62338),(5,t62339),(7,t62340),(9,t62341)])
theorem t33171_ok : checkTreeNode 12 85 9 [1,6,8,0,3,0,4,0,5,0,2] [] [] t33171 = true := by
  dsimp only [t33171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62337_ok,t62338_ok,t62339_ok,t62340_ok,t62341_ok]
  decide +kernel
def t33170 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t33170_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,4,0,5,0,2] [8] [] t33170 = true := by
  decide +kernel
def t16656 : CertTree := (.branch false t33203 [(1,t33204),(2,t33205),(3,t33206),(5,t33207),(7,t33208)])
theorem t16656_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,4,0,6,5,2] [] [] t16656 = true := by
  dsimp only [t16656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33203_ok,t33204_ok,t33205_ok,t33206_ok,t33207_ok,t33208_ok]
  decide +kernel
def t16655 : CertTree := (.branch false t33197 [(1,t33198),(2,t33199),(3,t33200),(5,t33201),(8,t33202)])
theorem t16655_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,4,6,0,5,2] [] [] t16655 = true := by
  dsimp only [t16655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33197_ok,t33198_ok,t33199_ok,t33200_ok,t33201_ok,t33202_ok]
  decide +kernel
def t16654 : CertTree := (.branch false t33191 [(1,t33192),(2,t33193),(5,t33194),(7,t33195),(8,t33196)])
theorem t16654_ok : checkTreeNode 12 85 8 [1,0,0,6,3,0,4,0,0,5,2] [] [] t16654 = true := by
  dsimp only [t16654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33191_ok,t33192_ok,t33193_ok,t33194_ok,t33195_ok,t33196_ok]
  decide +kernel
def t16653 : CertTree := (.branch false t33185 [(1,t33186),(3,t33187),(5,t33188),(7,t33189),(8,t33190)])
theorem t16653_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,4,0,0,5,2] [] [] t16653 = true := by
  dsimp only [t16653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33185_ok,t33186_ok,t33187_ok,t33188_ok,t33189_ok,t33190_ok]
  decide +kernel
def t16652 : CertTree := (.conflictDup 6 8 8 10)
theorem t16652_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,4,7,5,6,2] [] [] t16652 = true := by
  decide +kernel
def t16651 : CertTree := (.conflictDup 5 7 8 10)
theorem t16651_ok : checkTreeNode 12 85 8 [1,0,0,0,3,7,4,0,5,6,2] [] [] t16651 = true := by
  decide +kernel
def t16650 : CertTree := (.advance 9 11 t33184)
theorem t16650_ok : checkTreeNode 12 85 8 [1,0,0,7,3,0,4,0,5,6,2] [] [] t16650 = true := by
  dsimp only [t16650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33184_ok]
  decide +kernel
def t16649 : CertTree := (.advance 9 11 t33183)
theorem t16649_ok : checkTreeNode 12 85 8 [1,0,7,0,3,0,4,0,5,6,2] [] [] t16649 = true := by
  dsimp only [t16649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33183_ok]
  decide +kernel
def t16648 : CertTree := (.conflictDup 0 2 9 11)
theorem t16648_ok : checkTreeNode 12 85 8 [1,7,0,0,3,0,4,0,5,6,2] [] [] t16648 = true := by
  decide +kernel
def t16647 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t16647_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,4,0,5,6,2] [7] [] t16647 = true := by
  decide +kernel
def t16646 : CertTree := (.conflictDup 3 5 9 11)
theorem t16646_ok : checkTreeNode 12 85 8 [1,0,0,6,3,0,4,0,5,7,2] [] [] t16646 = true := by
  decide +kernel
def t16645 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c99262873106962882),(561,p 0x172d4916a40b51c99062873106962882),(94,p 0x172d4916a40b51c99062873105962882),(327,p 0x2e5a923c731438e1882),(514,p 0x2e5a9234631438e1882),(93,p 0x2e5a9234631438a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t16645_ok : checkTreeNode 12 85 8 [1,0,0,6,3,0,4,7,5,0,2] [] [] t16645 = true := by
  decide +kernel
def t16644 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t16644_ok : checkTreeNode 12 85 8 [1,0,0,6,3,7,4,0,5,0,2] [] [] t16644 = true := by
  decide +kernel
def t16643 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t16643_ok : checkTreeNode 12 85 8 [1,0,7,6,3,0,4,0,5,0,2] [] [] t16643 = true := by
  decide +kernel
def t16642 : CertTree := (.advance 0 2 t33182)
theorem t16642_ok : checkTreeNode 12 85 8 [1,7,0,6,3,0,4,0,5,0,2] [] [] t16642 = true := by
  dsimp only [t16642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33182_ok]
  decide +kernel
def t16641 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t16641_ok : checkTreeNode 12 85 8 [1,0,0,6,3,0,4,0,5,0,2] [7] [] t16641 = true := by
  decide +kernel
def t16640 : CertTree := (.branch false t33177 [(1,t33178),(3,t33179),(5,t33180),(7,t33181)])
theorem t16640_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,4,0,5,7,2] [] [] t16640 = true := by
  dsimp only [t16640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33177_ok,t33178_ok,t33179_ok,t33180_ok,t33181_ok]
  decide +kernel
def t16639 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16639_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,4,7,5,0,2] [] [] t16639 = true := by
  decide +kernel
def t16638 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16638_ok : checkTreeNode 12 85 8 [1,0,6,0,3,7,4,0,5,0,2] [] [] t16638 = true := by
  decide +kernel
def t16637 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t16637_ok : checkTreeNode 12 85 8 [1,0,6,7,3,0,4,0,5,0,2] [] [] t16637 = true := by
  decide +kernel
def t16636 : CertTree := (.advance 0 2 t33176)
theorem t16636_ok : checkTreeNode 12 85 8 [1,7,6,0,3,0,4,0,5,0,2] [] [] t16636 = true := by
  dsimp only [t16636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33176_ok]
  decide +kernel
def t16635 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t16635_ok : checkTreeNode 12 85 8 [1,0,6,0,3,0,4,0,5,0,2] [7] [] t16635 = true := by
  decide +kernel
def t16634 : CertTree := (.branch false t33170 [(2,t33171),(3,t33172),(5,t33173),(7,t33174),(9,t33175)])
theorem t16634_ok : checkTreeNode 12 85 8 [1,6,0,0,3,0,4,0,5,0,2] [] [] t16634 = true := by
  dsimp only [t16634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33170_ok,t33171_ok,t33172_ok,t33173_ok,t33174_ok,t33175_ok]
  decide +kernel
def t7726 : CertTree := (.advance 9 11 t16656)
theorem t7726_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,0,6,5,2] [] [] t7726 = true := by
  dsimp only [t7726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16656_ok]
  decide +kernel
def t7725 : CertTree := (.advance 9 11 t16655)
theorem t7725_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,6,0,5,2] [] [] t7725 = true := by
  dsimp only [t7725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16655_ok]
  decide +kernel
def t7724 : CertTree := (.dual 10007 [(364,p 0x175cb41c5a0c2d052289e3882),(91,p 0x175c941c420c21051e58e1882),(90,p 0x5d121071e38e1882),(1122,p 0x5d121071638e1882),(91,p 0x5d121071638a1082),(121,p 0x421010840a1082)] [])
theorem t7724_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,4,0,0,5,2] [] [] t7724 = true := by
  decide +kernel
def t7723 : CertTree := (.advance 9 11 t16654)
theorem t7723_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,4,0,0,5,2] [] [] t7723 = true := by
  dsimp only [t7723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16654_ok]
  decide +kernel
def t7722 : CertTree := (.advance 9 11 t16653)
theorem t7722_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,4,0,0,5,2] [] [] t7722 = true := by
  dsimp only [t7722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16653_ok]
  decide +kernel
def t7721 : CertTree := (.conflictDup 0 2 9 11)
theorem t7721_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,4,0,0,5,2] [] [] t7721 = true := by
  decide +kernel
def t7720 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t7720_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,0,0,5,2] [6] [] t7720 = true := by
  decide +kernel
def t7719 : CertTree := (.branch false t16647 [(1,t16648),(2,t16649),(3,t16650),(5,t16651),(7,t16652)])
theorem t7719_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,0,5,6,2] [] [] t7719 = true := by
  dsimp only [t7719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16647_ok,t16648_ok,t16649_ok,t16650_ok,t16651_ok,t16652_ok]
  decide +kernel
def t7718 : CertTree := (.dual 10002 [(93,p 0x2e5a922d4816a39324c51e6962882),(561,p 0x2e5a922d4816a39320c51e6962882),(94,p 0x2e5a922d4816a39320c51e5962882),(327,p 0xb96a48f1cc51638e1882),(514,p 0xb96a48d18c51638e1882),(93,p 0xb96a48d18c51638a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t7718_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,6,5,0,2] [] [] t7718 = true := by
  decide +kernel
def t7717 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t7717_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,4,0,5,0,2] [] [] t7717 = true := by
  decide +kernel
def t7716 : CertTree := (.branch false t16641 [(1,t16642),(2,t16643),(5,t16644),(7,t16645),(9,t16646)])
theorem t7716_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,4,0,5,0,2] [] [] t7716 = true := by
  dsimp only [t7716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16641_ok,t16642_ok,t16643_ok,t16644_ok,t16645_ok,t16646_ok]
  decide +kernel
def t7715 : CertTree := (.branch false t16635 [(1,t16636),(3,t16637),(5,t16638),(7,t16639),(9,t16640)])
theorem t7715_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,4,0,5,0,2] [] [] t7715 = true := by
  dsimp only [t7715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16635_ok,t16636_ok,t16637_ok,t16638_ok,t16639_ok,t16640_ok]
  decide +kernel
def t7714 : CertTree := (.advance 0 2 t16634)
theorem t7714_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,4,0,5,0,2] [] [] t7714 = true := by
  dsimp only [t7714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16634_ok]
  decide +kernel
def t7713 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t7713_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,4,0,5,0,2] [6] [] t7713 = true := by
  decide +kernel
def t2986 : CertTree := (.dual 48 [(2,p 0xbae5a505d320c51e6962882),(1,p 0xbae5a504d11cc51a5922082),(2,p 0xbae5a504511cc51a4922082),(3,p 0x2e5a5244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t2986_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,4,0,0,2] [5] [] t2986 = true := by
  decide +kernel
def t2985 : CertTree := (.branch false t7720 [(1,t7721),(2,t7722),(3,t7723),(5,t7724),(7,t7725),(8,t7726)])
theorem t2985_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,4,0,0,5,2] [] [] t2985 = true := by
  dsimp only [t2985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7720_ok,t7721_ok,t7722_ok,t7723_ok,t7724_ok,t7725_ok,t7726_ok]
  decide +kernel
def t2984 : CertTree := (.branch false t7713 [(1,t7714),(2,t7715),(3,t7716),(5,t7717),(7,t7718),(9,t7719)])
theorem t2984_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,4,0,5,0,2] [] [] t2984 = true := by
  dsimp only [t2984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7713_ok,t7714_ok,t7715_ok,t7716_ok,t7717_ok,t7718_ok,t7719_ok]
  decide +kernel
end Pure12L85
