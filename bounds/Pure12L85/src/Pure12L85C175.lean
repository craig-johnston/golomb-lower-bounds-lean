import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208427 : CertTree := (.conflictDup 1 3 7 9)
theorem t208427_ok : checkTreeNode 12 85 16 [1,7,13,10,2,0,4,15,5,6,3] [] [] t208427 = true := by
  decide +kernel
def t208426 : CertTree := (.conflictDup 0 3 4 7)
theorem t208426_ok : checkTreeNode 12 85 16 [1,7,13,10,2,15,4,0,5,6,3] [] [] t208426 = true := by
  decide +kernel
def t208425 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t208425_ok : checkTreeNode 12 85 16 [1,7,13,10,2,0,4,0,5,6,3] [15] [] t208425 = true := by
  decide +kernel
def t208424 : CertTree := (.conflictDup 4 6 8 10)
theorem t208424_ok : checkTreeNode 12 85 16 [1,7,5,0,2,15,4,10,11,6,3] [] [] t208424 = true := by
  decide +kernel
def t208423 : CertTree := (.conflictDup 2 4 8 11)
theorem t208423_ok : checkTreeNode 12 85 16 [1,7,5,15,2,0,4,10,11,6,3] [] [] t208423 = true := by
  decide +kernel
def t208422 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208422_ok : checkTreeNode 12 85 16 [1,7,5,0,2,0,4,10,11,6,3] [15] [] t208422 = true := by
  decide +kernel
def t208421 : CertTree := (.conflictDup 4 6 8 10)
theorem t208421_ok : checkTreeNode 12 85 16 [1,5,7,0,2,15,4,10,9,8,3] [] [] t208421 = true := by
  decide +kernel
def t208420 : CertTree := (.conflictDup 3 5 8 10)
theorem t208420_ok : checkTreeNode 12 85 16 [1,5,7,15,2,0,4,10,9,8,3] [] [] t208420 = true := by
  decide +kernel
def t208419 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208419_ok : checkTreeNode 12 85 16 [1,5,7,0,2,0,4,10,9,8,3] [15] [] t208419 = true := by
  decide +kernel
def t202247 : CertTree := (.branch false t208425 [(5,t208426),(7,t208427)])
theorem t202247_ok : checkTreeNode 12 85 15 [1,7,13,10,2,0,4,0,5,6,3] [] [] t202247 = true := by
  dsimp only [t202247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208425_ok,t208426_ok,t208427_ok]
  decide +kernel
def t202246 : CertTree := (.conflictDup 4 6 8 10)
theorem t202246_ok : checkTreeNode 12 85 15 [1,7,5,0,2,14,4,11,10,6,3] [] [] t202246 = true := by
  decide +kernel
def t202245 : CertTree := (.conflictDup 2 4 8 11)
theorem t202245_ok : checkTreeNode 12 85 15 [1,7,5,14,2,0,4,11,10,6,3] [] [] t202245 = true := by
  decide +kernel
def t202244 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202244_ok : checkTreeNode 12 85 15 [1,7,5,0,2,0,4,11,10,6,3] [14] [] t202244 = true := by
  decide +kernel
def t202243 : CertTree := (.branch false t208422 [(3,t208423),(5,t208424)])
theorem t202243_ok : checkTreeNode 12 85 15 [1,7,5,0,2,0,4,10,11,6,3] [] [] t202243 = true := by
  dsimp only [t202243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208422_ok,t208423_ok,t208424_ok]
  decide +kernel
def t202242 : CertTree := (.conflictDup 3 6 7 9)
theorem t202242_ok : checkTreeNode 12 85 15 [1,5,0,8,2,11,4,14,7,9,3] [] [] t202242 = true := by
  decide +kernel
def t202241 : CertTree := (.conflictDup 1 3 8 11)
theorem t202241_ok : checkTreeNode 12 85 15 [1,5,14,8,2,11,4,0,7,9,3] [] [] t202241 = true := by
  decide +kernel
def t202240 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202240_ok : checkTreeNode 12 85 15 [1,5,0,8,2,11,4,0,7,9,3] [14] [] t202240 = true := by
  decide +kernel
def t202239 : CertTree := (.branch false t208419 [(3,t208420),(5,t208421)])
theorem t202239_ok : checkTreeNode 12 85 15 [1,5,7,0,2,0,4,10,9,8,3] [] [] t202239 = true := by
  dsimp only [t202239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208419_ok,t208420_ok,t208421_ok]
  decide +kernel
def t188215 : CertTree := (.dual 10000 [(556,p 0x4c931439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t188215_ok : checkTreeNode 12 85 14 [1,7,0,10,2,0,4,13,5,6,3] [] [] t188215 = true := by
  decide +kernel
def t188214 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t188214_ok : checkTreeNode 12 85 14 [1,7,0,10,2,13,4,0,5,6,3] [] [] t188214 = true := by
  decide +kernel
def t188213 : CertTree := (.advance 8 11 t202247)
theorem t188213_ok : checkTreeNode 12 85 14 [1,7,13,10,2,0,4,0,5,6,3] [] [] t188213 = true := by
  dsimp only [t188213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202247_ok]
  decide +kernel
def t188212 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t188212_ok : checkTreeNode 12 85 14 [1,7,0,10,2,0,4,0,5,6,3] [13] [] t188212 = true := by
  decide +kernel
def t188211 : CertTree := (.branch false t202244 [(3,t202245),(5,t202246)])
theorem t188211_ok : checkTreeNode 12 85 14 [1,7,5,0,2,0,4,11,10,6,3] [] [] t188211 = true := by
  dsimp only [t188211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202244_ok,t202245_ok,t202246_ok]
  decide +kernel
def t188210 : CertTree := (.advance 6 8 t202243)
theorem t188210_ok : checkTreeNode 12 85 14 [1,7,5,0,2,0,4,10,11,6,3] [] [] t188210 = true := by
  dsimp only [t188210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202243_ok]
  decide +kernel
def t188209 : CertTree := (.conflictDup 4 7 7 9)
theorem t188209_ok : checkTreeNode 12 85 14 [1,5,9,0,2,13,4,8,11,7,3] [] [] t188209 = true := by
  decide +kernel
def t188208 : CertTree := (.conflictDup 1 5 7 11)
theorem t188208_ok : checkTreeNode 12 85 14 [1,5,9,13,2,0,4,8,11,7,3] [] [] t188208 = true := by
  decide +kernel
def t188207 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t188207_ok : checkTreeNode 12 85 14 [1,5,9,0,2,0,4,8,11,7,3] [13] [] t188207 = true := by
  decide +kernel
def t188206 : CertTree := (.branch false t202240 [(2,t202241),(7,t202242)])
theorem t188206_ok : checkTreeNode 12 85 14 [1,5,0,8,2,11,4,0,7,9,3] [] [] t188206 = true := by
  dsimp only [t188206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202240_ok,t202241_ok,t202242_ok]
  decide +kernel
def t188205 : CertTree := (.advance 6 8 t202239)
theorem t188205_ok : checkTreeNode 12 85 14 [1,5,7,0,2,0,4,10,9,8,3] [] [] t188205 = true := by
  dsimp only [t188205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202239_ok]
  decide +kernel
def t161054 : CertTree := (.branch false t188212 [(2,t188213),(5,t188214),(7,t188215)])
theorem t161054_ok : checkTreeNode 12 85 13 [1,7,0,10,2,0,4,0,5,6,3] [] [] t161054 = true := by
  dsimp only [t161054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188212_ok,t188213_ok,t188214_ok,t188215_ok]
  decide +kernel
def t161053 : CertTree := (.conflictDup 1 3 7 9)
theorem t161053_ok : checkTreeNode 12 85 13 [1,7,10,0,2,0,4,12,5,6,3] [] [] t161053 = true := by
  decide +kernel
def t161052 : CertTree := (.conflictDup 4 6 8 11)
theorem t161052_ok : checkTreeNode 12 85 13 [1,7,10,0,2,12,4,0,5,6,3] [] [] t161052 = true := by
  decide +kernel
def t161051 : CertTree := (.conflictDup 3 5 8 11)
theorem t161051_ok : checkTreeNode 12 85 13 [1,7,10,12,2,0,4,0,5,6,3] [] [] t161051 = true := by
  decide +kernel
def t161050 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t161050_ok : checkTreeNode 12 85 13 [1,7,10,0,2,0,4,0,5,6,3] [12] [] t161050 = true := by
  decide +kernel
def t161049 : CertTree := (.advance 0 3 t188211)
theorem t161049_ok : checkTreeNode 12 85 13 [1,7,5,0,2,0,4,11,10,6,3] [] [] t161049 = true := by
  dsimp only [t161049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188211_ok]
  decide +kernel
def t161048 : CertTree := (.advance 0 3 t188210)
theorem t161048_ok : checkTreeNode 12 85 13 [1,7,5,0,2,0,4,10,11,6,3] [] [] t161048 = true := by
  dsimp only [t161048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188210_ok]
  decide +kernel
def t161047 : CertTree := (.dual 10000 [(556,p 0x4c931439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t161047_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,4,12,8,7,3] [] [] t161047 = true := by
  decide +kernel
def t161046 : CertTree := (.conflictDup 4 7 8 11)
theorem t161046_ok : checkTreeNode 12 85 13 [1,5,0,9,2,12,4,0,8,7,3] [] [] t161046 = true := by
  decide +kernel
def t161045 : CertTree := (.conflictDup 0 3 8 11)
theorem t161045_ok : checkTreeNode 12 85 13 [1,5,12,9,2,0,4,0,8,7,3] [] [] t161045 = true := by
  decide +kernel
def t161044 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t161044_ok : checkTreeNode 12 85 13 [1,5,0,9,2,0,4,0,8,7,3] [12] [] t161044 = true := by
  decide +kernel
def t161043 : CertTree := (.branch false t188207 [(3,t188208),(5,t188209)])
theorem t161043_ok : checkTreeNode 12 85 13 [1,5,9,0,2,0,4,8,11,7,3] [] [] t161043 = true := by
  dsimp only [t161043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188207_ok,t188208_ok,t188209_ok]
  decide +kernel
def t161042 : CertTree := (.conflictDup 5 7 8 10)
theorem t161042_ok : checkTreeNode 12 85 13 [1,5,8,0,2,12,4,11,9,7,3] [] [] t161042 = true := by
  decide +kernel
def t161041 : CertTree := (.conflictDup 1 5 7 10)
theorem t161041_ok : checkTreeNode 12 85 13 [1,5,8,12,2,0,4,11,9,7,3] [] [] t161041 = true := by
  decide +kernel
def t161040 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t161040_ok : checkTreeNode 12 85 13 [1,5,8,0,2,0,4,11,9,7,3] [12] [] t161040 = true := by
  decide +kernel
def t161039 : CertTree := (.advance 4 6 t188206)
theorem t161039_ok : checkTreeNode 12 85 13 [1,5,0,8,2,11,4,0,7,9,3] [] [] t161039 = true := by
  dsimp only [t161039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188206_ok]
  decide +kernel
def t161038 : CertTree := (.advance 0 3 t188205)
theorem t161038_ok : checkTreeNode 12 85 13 [1,5,7,0,2,0,4,10,9,8,3] [] [] t161038 = true := by
  dsimp only [t161038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188205_ok]
  decide +kernel
def t122802 : CertTree := (.advance 3 5 t161054)
theorem t122802_ok : checkTreeNode 12 85 12 [1,7,0,10,2,0,4,0,5,6,3] [] [] t122802 = true := by
  dsimp only [t122802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161054_ok]
  decide +kernel
def t122801 : CertTree := (.branch false t161050 [(3,t161051),(5,t161052),(7,t161053)])
theorem t122801_ok : checkTreeNode 12 85 12 [1,7,10,0,2,0,4,0,5,6,3] [] [] t122801 = true := by
  dsimp only [t122801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161050_ok,t161051_ok,t161052_ok,t161053_ok]
  decide +kernel
def t122800 : CertTree := (.dual 10 [(1,p 0x4c8314398834518828c2)] [])
theorem t122800_ok : checkTreeNode 12 85 12 [1,6,0,8,2,0,4,11,5,9,3] [] [] t122800 = true := by
  decide +kernel
def t122799 : CertTree := (.conflictDup 4 7 8 11)
theorem t122799_ok : checkTreeNode 12 85 12 [1,6,0,8,2,11,4,0,5,9,3] [] [] t122799 = true := by
  decide +kernel
def t122798 : CertTree := (.conflictDup 1 3 8 11)
theorem t122798_ok : checkTreeNode 12 85 12 [1,6,11,8,2,0,4,0,5,9,3] [] [] t122798 = true := by
  decide +kernel
def t122797 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122797_ok : checkTreeNode 12 85 12 [1,6,0,8,2,0,4,0,5,9,3] [11] [] t122797 = true := by
  decide +kernel
def t122796 : CertTree := (.advance 1 3 t161049)
theorem t122796_ok : checkTreeNode 12 85 12 [1,7,5,0,2,0,4,11,10,6,3] [] [] t122796 = true := by
  dsimp only [t122796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161049_ok]
  decide +kernel
def t122795 : CertTree := (.conflictDup 0 3 4 6)
theorem t122795_ok : checkTreeNode 12 85 12 [1,7,5,0,2,11,4,0,10,6,3] [] [] t122795 = true := by
  decide +kernel
def t122794 : CertTree := (.conflictDup 2 4 8 10)
theorem t122794_ok : checkTreeNode 12 85 12 [1,7,5,11,2,0,4,0,10,6,3] [] [] t122794 = true := by
  decide +kernel
def t122793 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t122793_ok : checkTreeNode 12 85 12 [1,7,5,0,2,0,4,0,10,6,3] [11] [] t122793 = true := by
  decide +kernel
def t122792 : CertTree := (.advance 1 3 t161048)
theorem t122792_ok : checkTreeNode 12 85 12 [1,7,5,0,2,0,4,10,11,6,3] [] [] t122792 = true := by
  dsimp only [t122792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161048_ok]
  decide +kernel
def t122791 : CertTree := (.conflictDup 0 3 4 6)
theorem t122791_ok : checkTreeNode 12 85 12 [1,7,5,0,2,11,4,10,0,6,3] [] [] t122791 = true := by
  decide +kernel
def t122790 : CertTree := (.conflictDup 0 3 3 5)
theorem t122790_ok : checkTreeNode 12 85 12 [1,7,5,11,2,0,4,10,0,6,3] [] [] t122790 = true := by
  decide +kernel
def t122789 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122789_ok : checkTreeNode 12 85 12 [1,7,5,0,2,0,4,10,0,6,3] [11] [] t122789 = true := by
  decide +kernel
def t122788 : CertTree := (.branch false t161044 [(2,t161045),(5,t161046),(7,t161047)])
theorem t122788_ok : checkTreeNode 12 85 12 [1,5,0,9,2,0,4,0,8,7,3] [] [] t122788 = true := by
  dsimp only [t122788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161044_ok,t161045_ok,t161046_ok,t161047_ok]
  decide +kernel
def t122787 : CertTree := (.advance 6 8 t161043)
theorem t122787_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,4,8,11,7,3] [] [] t122787 = true := by
  dsimp only [t122787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161043_ok]
  decide +kernel
def t122786 : CertTree := (.conflictDup 0 3 5 7)
theorem t122786_ok : checkTreeNode 12 85 12 [1,5,9,0,2,11,4,8,0,7,3] [] [] t122786 = true := by
  decide +kernel
def t122785 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t122785_ok : checkTreeNode 12 85 12 [1,5,9,11,2,0,4,8,0,7,3] [] [] t122785 = true := by
  decide +kernel
def t122784 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122784_ok : checkTreeNode 12 85 12 [1,5,9,0,2,0,4,8,0,7,3] [11] [] t122784 = true := by
  decide +kernel
def t122783 : CertTree := (.branch false t161040 [(3,t161041),(5,t161042)])
theorem t122783_ok : checkTreeNode 12 85 12 [1,5,8,0,2,0,4,11,9,7,3] [] [] t122783 = true := by
  dsimp only [t122783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161040_ok,t161041_ok,t161042_ok]
  decide +kernel
def t122782 : CertTree := (.conflictDup 1 3 4 6)
theorem t122782_ok : checkTreeNode 12 85 12 [1,5,8,0,2,11,4,0,9,7,3] [] [] t122782 = true := by
  decide +kernel
def t122781 : CertTree := (.conflictDup 2 4 8 11)
theorem t122781_ok : checkTreeNode 12 85 12 [1,5,8,11,2,0,4,0,9,7,3] [] [] t122781 = true := by
  decide +kernel
def t122780 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t122780_ok : checkTreeNode 12 85 12 [1,5,8,0,2,0,4,0,9,7,3] [11] [] t122780 = true := by
  decide +kernel
def t122779 : CertTree := (.dual 10 [(1,p 0x4c8314398834518828c2)] [])
theorem t122779_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,4,11,7,9,3] [] [] t122779 = true := by
  decide +kernel
def t122778 : CertTree := (.advance 9 11 t161039)
theorem t122778_ok : checkTreeNode 12 85 12 [1,5,0,8,2,11,4,0,7,9,3] [] [] t122778 = true := by
  dsimp only [t122778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161039_ok]
  decide +kernel
def t122777 : CertTree := (.conflictDup 2 4 8 11)
theorem t122777_ok : checkTreeNode 12 85 12 [1,5,11,8,2,0,4,0,7,9,3] [] [] t122777 = true := by
  decide +kernel
def t122776 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122776_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,4,0,7,9,3] [11] [] t122776 = true := by
  decide +kernel
def t122775 : CertTree := (.advance 1 3 t161038)
theorem t122775_ok : checkTreeNode 12 85 12 [1,5,7,0,2,0,4,10,9,8,3] [] [] t122775 = true := by
  dsimp only [t122775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161038_ok]
  decide +kernel
def t85773 : CertTree := (.conflictDup 6 8 8 11)
theorem t85773_ok : checkTreeNode 12 85 11 [1,7,0,0,2,0,4,10,5,6,3] [] [] t85773 = true := by
  decide +kernel
def t85772 : CertTree := (.conflictDup 5 7 8 11)
theorem t85772_ok : checkTreeNode 12 85 11 [1,7,0,0,2,10,4,0,5,6,3] [] [] t85772 = true := by
  decide +kernel
def t85771 : CertTree := (.advance 8 10 t122802)
theorem t85771_ok : checkTreeNode 12 85 11 [1,7,0,10,2,0,4,0,5,6,3] [] [] t85771 = true := by
  dsimp only [t85771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122802_ok]
  decide +kernel
def t85770 : CertTree := (.advance 8 10 t122801)
theorem t85770_ok : checkTreeNode 12 85 11 [1,7,10,0,2,0,4,0,5,6,3] [] [] t85770 = true := by
  dsimp only [t85770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122801_ok]
  decide +kernel
def t85769 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t85769_ok : checkTreeNode 12 85 11 [1,7,0,0,2,0,4,0,5,6,3] [10] [] t85769 = true := by
  decide +kernel
def t85768 : CertTree := (.branch false t122797 [(2,t122798),(5,t122799),(7,t122800)])
theorem t85768_ok : checkTreeNode 12 85 11 [1,6,0,8,2,0,4,0,5,9,3] [] [] t85768 = true := by
  dsimp only [t85768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122797_ok,t122798_ok,t122799_ok,t122800_ok]
  decide +kernel
def t85767 : CertTree := (.branch false t122793 [(3,t122794),(5,t122795),(7,t122796)])
theorem t85767_ok : checkTreeNode 12 85 11 [1,7,5,0,2,0,4,0,10,6,3] [] [] t85767 = true := by
  dsimp only [t85767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122793_ok,t122794_ok,t122795_ok,t122796_ok]
  decide +kernel
def t85766 : CertTree := (.branch false t122789 [(3,t122790),(5,t122791),(8,t122792)])
theorem t85766_ok : checkTreeNode 12 85 11 [1,7,5,0,2,0,4,10,0,6,3] [] [] t85766 = true := by
  dsimp only [t85766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122789_ok,t122790_ok,t122791_ok,t122792_ok]
  decide +kernel
def t85765 : CertTree := (.conflictDup 1 3 4 6)
theorem t85765_ok : checkTreeNode 12 85 11 [1,7,5,0,2,10,4,0,0,6,3] [] [] t85765 = true := by
  decide +kernel
def t85764 : CertTree := (.conflictDup 1 3 3 5)
theorem t85764_ok : checkTreeNode 12 85 11 [1,7,5,10,2,0,4,0,0,6,3] [] [] t85764 = true := by
  decide +kernel
def t85763 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85763_ok : checkTreeNode 12 85 11 [1,7,5,0,2,0,4,0,0,6,3] [10] [] t85763 = true := by
  decide +kernel
def t85762 : CertTree := (.advance 3 5 t122788)
theorem t85762_ok : checkTreeNode 12 85 11 [1,5,0,9,2,0,4,0,8,7,3] [] [] t85762 = true := by
  dsimp only [t85762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122788_ok]
  decide +kernel
def t85761 : CertTree := (.branch false t122784 [(3,t122785),(5,t122786),(8,t122787)])
theorem t85761_ok : checkTreeNode 12 85 11 [1,5,9,0,2,0,4,8,0,7,3] [] [] t85761 = true := by
  dsimp only [t85761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122784_ok,t122785_ok,t122786_ok,t122787_ok]
  decide +kernel
def t85760 : CertTree := (.branch false t122780 [(3,t122781),(5,t122782),(7,t122783)])
theorem t85760_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,4,0,9,7,3] [] [] t85760 = true := by
  dsimp only [t85760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122780_ok,t122781_ok,t122782_ok,t122783_ok]
  decide +kernel
def t85759 : CertTree := (.branch false t122776 [(2,t122777),(5,t122778),(7,t122779)])
theorem t85759_ok : checkTreeNode 12 85 11 [1,5,0,8,2,0,4,0,7,9,3] [] [] t85759 = true := by
  dsimp only [t85759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122776_ok,t122777_ok,t122778_ok,t122779_ok]
  decide +kernel
def t85758 : CertTree := (.conflictDup 0 3 6 8)
theorem t85758_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,4,10,7,9,3] [] [] t85758 = true := by
  decide +kernel
def t85757 : CertTree := (.conflictDup 4 6 9 11)
theorem t85757_ok : checkTreeNode 12 85 11 [1,5,8,0,2,10,4,0,7,9,3] [] [] t85757 = true := by
  decide +kernel
def t85756 : CertTree := (.conflictDup 3 5 9 11)
theorem t85756_ok : checkTreeNode 12 85 11 [1,5,8,10,2,0,4,0,7,9,3] [] [] t85756 = true := by
  decide +kernel
def t85755 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85755_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,4,0,7,9,3] [10] [] t85755 = true := by
  decide +kernel
def t85754 : CertTree := (.dual 9 [(1,p 0x4c931468a41852082902)] [])
theorem t85754_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,4,7,10,9,3] [] [] t85754 = true := by
  decide +kernel
def t85753 : CertTree := (.conflictDup 4 6 9 11)
theorem t85753_ok : checkTreeNode 12 85 11 [1,5,8,0,2,10,4,7,0,9,3] [] [] t85753 = true := by
  decide +kernel
def t85752 : CertTree := (.conflictDup 3 5 9 11)
theorem t85752_ok : checkTreeNode 12 85 11 [1,5,8,10,2,0,4,7,0,9,3] [] [] t85752 = true := by
  decide +kernel
def t85751 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t85751_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,4,7,0,9,3] [10] [] t85751 = true := by
  decide +kernel
def t85750 : CertTree := (.advance 9 11 t122775)
theorem t85750_ok : checkTreeNode 12 85 11 [1,5,7,0,2,0,4,10,9,8,3] [] [] t85750 = true := by
  dsimp only [t85750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122775_ok]
  decide +kernel
def t85749 : CertTree := (.conflictDup 1 3 4 6)
theorem t85749_ok : checkTreeNode 12 85 11 [1,5,7,0,2,10,4,0,9,8,3] [] [] t85749 = true := by
  decide +kernel
def t85748 : CertTree := (.conflictDup 2 4 8 10)
theorem t85748_ok : checkTreeNode 12 85 11 [1,5,7,10,2,0,4,0,9,8,3] [] [] t85748 = true := by
  decide +kernel
def t85747 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85747_ok : checkTreeNode 12 85 11 [1,5,7,0,2,0,4,0,9,8,3] [10] [] t85747 = true := by
  decide +kernel
def t49900 : CertTree := (.branch false t85769 [(2,t85770),(3,t85771),(5,t85772),(7,t85773)])
theorem t49900_ok : checkTreeNode 12 85 10 [1,7,0,0,2,0,4,0,5,6,3] [] [] t49900 = true := by
  dsimp only [t49900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85769_ok,t85770_ok,t85771_ok,t85772_ok,t85773_ok]
  decide +kernel
def t49899 : CertTree := (.conflictDup 6 8 8 10)
theorem t49899_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,4,9,5,8,3] [] [] t49899 = true := by
  decide +kernel
def t49898 : CertTree := (.conflictDup 4 6 9 11)
theorem t49898_ok : checkTreeNode 12 85 10 [1,6,0,0,2,9,4,0,5,8,3] [] [] t49898 = true := by
  decide +kernel
def t49897 : CertTree := (.conflictDup 3 5 9 11)
theorem t49897_ok : checkTreeNode 12 85 10 [1,6,0,9,2,0,4,0,5,8,3] [] [] t49897 = true := by
  decide +kernel
def t49896 : CertTree := (.conflictDup 0 3 8 11)
theorem t49896_ok : checkTreeNode 12 85 10 [1,6,9,0,2,0,4,0,5,8,3] [] [] t49896 = true := by
  decide +kernel
def t49895 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49895_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,4,0,5,8,3] [9] [] t49895 = true := by
  decide +kernel
def t49894 : CertTree := (.advance 3 5 t85768)
theorem t49894_ok : checkTreeNode 12 85 10 [1,6,0,8,2,0,4,0,5,9,3] [] [] t49894 = true := by
  dsimp only [t49894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85768_ok]
  decide +kernel
def t49893 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t49893_ok : checkTreeNode 12 85 10 [1,6,0,8,2,0,4,9,5,0,3] [] [] t49893 = true := by
  decide +kernel
def t49892 : CertTree := (.dual 10004 [(455,p 0xb96a4972d071683094144a083c718838c2),(454,p 0x2e5a9254941c420c2c418820c2)] [])
theorem t49892_ok : checkTreeNode 12 85 10 [1,6,0,8,2,9,4,0,5,0,3] [] [] t49892 = true := by
  decide +kernel
def t49891 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49891_ok : checkTreeNode 12 85 10 [1,6,9,8,2,0,4,0,5,0,3] [] [] t49891 = true := by
  decide +kernel
def t49890 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t49890_ok : checkTreeNode 12 85 10 [1,6,0,8,2,0,4,0,5,0,3] [9] [] t49890 = true := by
  decide +kernel
def t49889 : CertTree := (.conflictDup 1 3 8 10)
theorem t49889_ok : checkTreeNode 12 85 10 [1,6,8,0,2,0,4,0,5,9,3] [] [] t49889 = true := by
  decide +kernel
def t49888 : CertTree := (.conflictDup 1 3 7 9)
theorem t49888_ok : checkTreeNode 12 85 10 [1,6,8,0,2,0,4,9,5,0,3] [] [] t49888 = true := by
  decide +kernel
def t49887 : CertTree := (.conflictDup 0 3 4 7)
theorem t49887_ok : checkTreeNode 12 85 10 [1,6,8,0,2,9,4,0,5,0,3] [] [] t49887 = true := by
  decide +kernel
def t49886 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49886_ok : checkTreeNode 12 85 10 [1,6,8,9,2,0,4,0,5,0,3] [] [] t49886 = true := by
  decide +kernel
def t49885 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49885_ok : checkTreeNode 12 85 10 [1,6,8,0,2,0,4,0,5,0,3] [9] [] t49885 = true := by
  decide +kernel
def t49884 : CertTree := (.branch false t85763 [(3,t85764),(5,t85765),(7,t85766),(8,t85767)])
theorem t49884_ok : checkTreeNode 12 85 10 [1,7,5,0,2,0,4,0,0,6,3] [] [] t49884 = true := by
  dsimp only [t49884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85763_ok,t85764_ok,t85765_ok,t85766_ok,t85767_ok]
  decide +kernel
def t49883 : CertTree := (.conflictDup 0 3 9 11)
theorem t49883_ok : checkTreeNode 12 85 10 [1,6,5,0,2,0,4,0,8,9,3] [] [] t49883 = true := by
  decide +kernel
def t49882 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t49882_ok : checkTreeNode 12 85 10 [1,6,5,0,2,0,4,9,8,0,3] [] [] t49882 = true := by
  decide +kernel
def t49881 : CertTree := (.conflictDup 1 3 4 6)
theorem t49881_ok : checkTreeNode 12 85 10 [1,6,5,0,2,9,4,0,8,0,3] [] [] t49881 = true := by
  decide +kernel
def t49880 : CertTree := (.conflictDup 1 3 3 5)
theorem t49880_ok : checkTreeNode 12 85 10 [1,6,5,9,2,0,4,0,8,0,3] [] [] t49880 = true := by
  decide +kernel
def t49879 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49879_ok : checkTreeNode 12 85 10 [1,6,5,0,2,0,4,0,8,0,3] [9] [] t49879 = true := by
  decide +kernel
def t49878 : CertTree := (.dual 33 [(2,p 0x990628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78e628b1c318818c2)] [])
theorem t49878_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,4,9,8,7,3] [] [] t49878 = true := by
  decide +kernel
def t49877 : CertTree := (.conflictDup 4 7 8 10)
theorem t49877_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,4,0,8,7,3] [] [] t49877 = true := by
  decide +kernel
def t49876 : CertTree := (.advance 9 11 t85762)
theorem t49876_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,4,0,8,7,3] [] [] t49876 = true := by
  dsimp only [t49876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85762_ok]
  decide +kernel
def t49875 : CertTree := (.conflictDup 0 3 8 10)
theorem t49875_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,4,0,8,7,3] [] [] t49875 = true := by
  decide +kernel
def t49874 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49874_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,4,0,8,7,3] [9] [] t49874 = true := by
  decide +kernel
def t49873 : CertTree := (.dual 33 [(2,p 0x990628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78e628b1c318818c2)] [])
theorem t49873_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,4,8,9,7,3] [] [] t49873 = true := by
  decide +kernel
def t49872 : CertTree := (.dual 9997 [(526,p 0x5cb4a05a4e2d261692913c618830c2),(351,p 0xb92940b1c318818c2),(702,p 0x12948b1c318818c2)] [])
theorem t49872_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,4,8,0,7,3] [] [] t49872 = true := by
  decide +kernel
def t49871 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t49871_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,4,8,0,7,3] [] [] t49871 = true := by
  decide +kernel
def t49870 : CertTree := (.advance 9 11 t85761)
theorem t49870_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,4,8,0,7,3] [] [] t49870 = true := by
  dsimp only [t49870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85761_ok]
  decide +kernel
def t49869 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t49869_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,4,8,0,7,3] [9] [] t49869 = true := by
  decide +kernel
def t49868 : CertTree := (.advance 9 11 t85760)
theorem t49868_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,4,0,9,7,3] [] [] t49868 = true := by
  dsimp only [t49868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85760_ok]
  decide +kernel
def t49867 : CertTree := (.conflictDup 1 3 6 8)
theorem t49867_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,4,9,0,7,3] [] [] t49867 = true := by
  decide +kernel
def t49866 : CertTree := (.conflictDup 1 3 5 7)
theorem t49866_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,4,0,0,7,3] [] [] t49866 = true := by
  decide +kernel
def t49865 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t49865_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,4,0,0,7,3] [] [] t49865 = true := by
  decide +kernel
def t49864 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t49864_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,4,0,0,7,3] [9] [] t49864 = true := by
  decide +kernel
def t49863 : CertTree := (.dual 33 [(2,p 0x990628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78e628b1c318818c2)] [])
theorem t49863_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,4,9,7,8,3] [] [] t49863 = true := by
  decide +kernel
def t49862 : CertTree := (.conflictDup 4 6 9 11)
theorem t49862_ok : checkTreeNode 12 85 10 [1,5,0,0,2,9,4,0,7,8,3] [] [] t49862 = true := by
  decide +kernel
def t49861 : CertTree := (.conflictDup 3 5 9 11)
theorem t49861_ok : checkTreeNode 12 85 10 [1,5,0,9,2,0,4,0,7,8,3] [] [] t49861 = true := by
  decide +kernel
def t49860 : CertTree := (.conflictDup 0 3 8 10)
theorem t49860_ok : checkTreeNode 12 85 10 [1,5,9,0,2,0,4,0,7,8,3] [] [] t49860 = true := by
  decide +kernel
def t49859 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t49859_ok : checkTreeNode 12 85 10 [1,5,0,0,2,0,4,0,7,8,3] [9] [] t49859 = true := by
  decide +kernel
def t49858 : CertTree := (.advance 3 5 t85759)
theorem t49858_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,4,0,7,9,3] [] [] t49858 = true := by
  dsimp only [t49858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85759_ok]
  decide +kernel
def t49857 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t49857_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,4,9,7,0,3] [] [] t49857 = true := by
  decide +kernel
def t49856 : CertTree := (.dual 10004 [(455,p 0xb96a4972d071683094144a083c718838c2),(454,p 0x2e5a9254941c420c2c418820c2)] [])
theorem t49856_ok : checkTreeNode 12 85 10 [1,5,0,8,2,9,4,0,7,0,3] [] [] t49856 = true := by
  decide +kernel
def t49855 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49855_ok : checkTreeNode 12 85 10 [1,5,9,8,2,0,4,0,7,0,3] [] [] t49855 = true := by
  decide +kernel
def t49854 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t49854_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,4,0,7,0,3] [9] [] t49854 = true := by
  decide +kernel
def t49853 : CertTree := (.branch false t85755 [(3,t85756),(5,t85757),(7,t85758)])
theorem t49853_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,4,0,7,9,3] [] [] t49853 = true := by
  dsimp only [t49853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85755_ok,t85756_ok,t85757_ok,t85758_ok]
  decide +kernel
def t49852 : CertTree := (.conflictDup 1 3 6 8)
theorem t49852_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,4,9,7,0,3] [] [] t49852 = true := by
  decide +kernel
def t49851 : CertTree := (.conflictDup 1 3 5 7)
theorem t49851_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,4,0,7,0,3] [] [] t49851 = true := by
  decide +kernel
def t49850 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49850_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,4,0,7,0,3] [] [] t49850 = true := by
  decide +kernel
def t49849 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49849_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,4,0,7,0,3] [9] [] t49849 = true := by
  decide +kernel
def t49848 : CertTree := (.branch false t85751 [(3,t85752),(5,t85753),(8,t85754)])
theorem t49848_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,4,7,0,9,3] [] [] t49848 = true := by
  dsimp only [t49848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85751_ok,t85752_ok,t85753_ok,t85754_ok]
  decide +kernel
def t49847 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t49847_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,4,7,9,0,3] [] [] t49847 = true := by
  decide +kernel
def t49846 : CertTree := (.conflictDup 4 6 6 8)
theorem t49846_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,4,7,0,0,3] [] [] t49846 = true := by
  decide +kernel
def t49845 : CertTree := (.conflictDup 3 5 6 8)
theorem t49845_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,4,7,0,0,3] [] [] t49845 = true := by
  decide +kernel
def t49844 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t49844_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,4,7,0,0,3] [9] [] t49844 = true := by
  decide +kernel
def t49843 : CertTree := (.branch false t85747 [(3,t85748),(5,t85749),(7,t85750)])
theorem t49843_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,4,0,9,8,3] [] [] t49843 = true := by
  dsimp only [t49843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85747_ok,t85748_ok,t85749_ok,t85750_ok]
  decide +kernel
def t49842 : CertTree := (.conflictDup 0 3 6 8)
theorem t49842_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,4,9,0,8,3] [] [] t49842 = true := by
  decide +kernel
def t49841 : CertTree := (.conflictDup 4 6 9 11)
theorem t49841_ok : checkTreeNode 12 85 10 [1,5,7,0,2,9,4,0,0,8,3] [] [] t49841 = true := by
  decide +kernel
def t49840 : CertTree := (.conflictDup 3 5 9 11)
theorem t49840_ok : checkTreeNode 12 85 10 [1,5,7,9,2,0,4,0,0,8,3] [] [] t49840 = true := by
  decide +kernel
def t49839 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t49839_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,4,0,0,8,3] [9] [] t49839 = true := by
  decide +kernel
def t49838 : CertTree := (.conflictDup 1 3 9 11)
theorem t49838_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,4,0,8,9,3] [] [] t49838 = true := by
  decide +kernel
def t49837 : CertTree := (.conflictDup 0 3 6 8)
theorem t49837_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,4,9,8,0,3] [] [] t49837 = true := by
  decide +kernel
def t49836 : CertTree := (.conflictDup 0 3 5 7)
theorem t49836_ok : checkTreeNode 12 85 10 [1,5,7,0,2,9,4,0,8,0,3] [] [] t49836 = true := by
  decide +kernel
def t49835 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t49835_ok : checkTreeNode 12 85 10 [1,5,7,9,2,0,4,0,8,0,3] [] [] t49835 = true := by
  decide +kernel
def t49834 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49834_ok : checkTreeNode 12 85 10 [1,5,7,0,2,0,4,0,8,0,3] [9] [] t49834 = true := by
  decide +kernel
def t25877 : CertTree := (.advance 9 11 t49900)
theorem t25877_ok : checkTreeNode 12 85 9 [1,7,0,0,2,0,4,0,5,6,3] [] [] t25877 = true := by
  dsimp only [t25877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49900_ok]
  decide +kernel
def t25876 : CertTree := (.branch false t49895 [(2,t49896),(3,t49897),(5,t49898),(7,t49899)])
theorem t25876_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,4,0,5,8,3] [] [] t25876 = true := by
  dsimp only [t25876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49895_ok,t49896_ok,t49897_ok,t49898_ok,t49899_ok]
  decide +kernel
def t25875 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25875_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,4,8,5,0,3] [] [] t25875 = true := by
  decide +kernel
def t25874 : CertTree := (.dual 10003 [(417,p 0x172d492e5a0e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t25874_ok : checkTreeNode 12 85 9 [1,6,0,0,2,8,4,0,5,0,3] [] [] t25874 = true := by
  decide +kernel
def t25873 : CertTree := (.branch false t49890 [(2,t49891),(5,t49892),(7,t49893),(9,t49894)])
theorem t25873_ok : checkTreeNode 12 85 9 [1,6,0,8,2,0,4,0,5,0,3] [] [] t25873 = true := by
  dsimp only [t25873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49890_ok,t49891_ok,t49892_ok,t49893_ok,t49894_ok]
  decide +kernel
def t25872 : CertTree := (.branch false t49885 [(3,t49886),(5,t49887),(7,t49888),(9,t49889)])
theorem t25872_ok : checkTreeNode 12 85 9 [1,6,8,0,2,0,4,0,5,0,3] [] [] t25872 = true := by
  dsimp only [t25872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49885_ok,t49886_ok,t49887_ok,t49888_ok,t49889_ok]
  decide +kernel
def t25871 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t25871_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,4,0,5,0,3] [8] [] t25871 = true := by
  decide +kernel
def t25870 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t25870_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,4,7,8,6,3] [] [] t25870 = true := by
  decide +kernel
def t25869 : CertTree := (.dual 10009 [(125,p 0x5cb4a05a4e2d2616929120831e3882),(188,p 0x5cb4a05a4e2d2614929120831e3882),(125,p 0x5cb4a05a4e2d261492911c831a3082),(1250,p 0x5a5214840e1882)] [])
theorem t25869_ok : checkTreeNode 12 85 9 [1,0,5,0,2,8,4,7,0,6,3] [] [] t25869 = true := by
  decide +kernel
def t25868 : CertTree := (.dual 10003 [(682,p 0x5cb4a05a4e4c8314398818c3162882),(151,p 0x2e5a502d2722398a1cc4162882),(228,p 0x2e5a50292722318a18c4122082),(984,p 0x18c60a1082)] [])
theorem t25868_ok : checkTreeNode 12 85 9 [1,0,5,8,2,0,4,7,0,6,3] [] [] t25868 = true := by
  decide +kernel
def t25867 : CertTree := (.conflictDup 0 2 9 11)
theorem t25867_ok : checkTreeNode 12 85 9 [1,8,5,0,2,0,4,7,0,6,3] [] [] t25867 = true := by
  decide +kernel
def t25866 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t25866_ok : checkTreeNode 12 85 9 [1,0,5,0,2,0,4,7,0,6,3] [8] [] t25866 = true := by
  decide +kernel
def t25865 : CertTree := (.advance 9 11 t49884)
theorem t25865_ok : checkTreeNode 12 85 9 [1,7,5,0,2,0,4,0,0,6,3] [] [] t25865 = true := by
  dsimp only [t25865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49884_ok]
  decide +kernel
def t25864 : CertTree := (.conflictDup 1 3 9 11)
theorem t25864_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,4,0,0,8,3] [] [] t25864 = true := by
  decide +kernel
def t25863 : CertTree := (.branch false t49879 [(3,t49880),(5,t49881),(7,t49882),(9,t49883)])
theorem t25863_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,4,0,8,0,3] [] [] t25863 = true := by
  dsimp only [t25863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49879_ok,t49880_ok,t49881_ok,t49882_ok,t49883_ok]
  decide +kernel
def t25862 : CertTree := (.conflictDup 0 3 6 8)
theorem t25862_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,4,8,0,0,3] [] [] t25862 = true := by
  decide +kernel
def t25861 : CertTree := (.conflictDup 0 3 5 7)
theorem t25861_ok : checkTreeNode 12 85 9 [1,6,5,0,2,8,4,0,0,0,3] [] [] t25861 = true := by
  decide +kernel
def t25860 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t25860_ok : checkTreeNode 12 85 9 [1,6,5,8,2,0,4,0,0,0,3] [] [] t25860 = true := by
  decide +kernel
def t25859 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t25859_ok : checkTreeNode 12 85 9 [1,6,5,0,2,0,4,0,0,0,3] [8] [] t25859 = true := by
  decide +kernel
def t25858 : CertTree := (.branch false t49874 [(2,t49875),(3,t49876),(5,t49877),(7,t49878)])
theorem t25858_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,4,0,8,7,3] [] [] t25858 = true := by
  dsimp only [t25858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49874_ok,t49875_ok,t49876_ok,t49877_ok,t49878_ok]
  decide +kernel
def t25857 : CertTree := (.branch false t49869 [(2,t49870),(3,t49871),(5,t49872),(8,t49873)])
theorem t25857_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,4,8,0,7,3] [] [] t25857 = true := by
  dsimp only [t25857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49869_ok,t49870_ok,t49871_ok,t49872_ok,t49873_ok]
  decide +kernel
def t25856 : CertTree := (.conflictDup 4 6 9 11)
theorem t25856_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,4,0,0,7,3] [] [] t25856 = true := by
  decide +kernel
def t25855 : CertTree := (.conflictDup 3 5 9 11)
theorem t25855_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,4,0,0,7,3] [] [] t25855 = true := by
  decide +kernel
def t25854 : CertTree := (.branch false t49864 [(3,t49865),(5,t49866),(7,t49867),(8,t49868)])
theorem t25854_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,4,0,0,7,3] [] [] t25854 = true := by
  dsimp only [t25854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49864_ok,t49865_ok,t49866_ok,t49867_ok,t49868_ok]
  decide +kernel
def t25853 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t25853_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,4,0,0,7,3] [8] [] t25853 = true := by
  decide +kernel
def t25852 : CertTree := (.branch false t49859 [(2,t49860),(3,t49861),(5,t49862),(7,t49863)])
theorem t25852_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,4,0,7,8,3] [] [] t25852 = true := by
  dsimp only [t25852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49859_ok,t49860_ok,t49861_ok,t49862_ok,t49863_ok]
  decide +kernel
def t25851 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25851_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,4,8,7,0,3] [] [] t25851 = true := by
  decide +kernel
def t25850 : CertTree := (.dual 10003 [(417,p 0x172d492e5a0e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t25850_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,4,0,7,0,3] [] [] t25850 = true := by
  decide +kernel
def t25849 : CertTree := (.branch false t49854 [(2,t49855),(5,t49856),(7,t49857),(9,t49858)])
theorem t25849_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,4,0,7,0,3] [] [] t25849 = true := by
  dsimp only [t25849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49854_ok,t49855_ok,t49856_ok,t49857_ok,t49858_ok]
  decide +kernel
def t25848 : CertTree := (.branch false t49849 [(3,t49850),(5,t49851),(7,t49852),(9,t49853)])
theorem t25848_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,4,0,7,0,3] [] [] t25848 = true := by
  dsimp only [t25848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49849_ok,t49850_ok,t49851_ok,t49852_ok,t49853_ok]
  decide +kernel
def t25847 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t25847_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,4,0,7,0,3] [8] [] t25847 = true := by
  decide +kernel
def t25846 : CertTree := (.conflictDup 6 8 9 11)
theorem t25846_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,4,7,0,8,3] [] [] t25846 = true := by
  decide +kernel
def t25845 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t25845_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,4,7,8,0,3] [] [] t25845 = true := by
  decide +kernel
def t25844 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e292612929134518828c2),(2,p 0x2e992940b1c318818c2)] [])
theorem t25844_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,4,7,0,0,3] [] [] t25844 = true := by
  decide +kernel
def t25843 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t25843_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,4,7,0,0,3] [] [] t25843 = true := by
  decide +kernel
def t25842 : CertTree := (.branch false t49844 [(3,t49845),(5,t49846),(8,t49847),(9,t49848)])
theorem t25842_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,4,7,0,0,3] [] [] t25842 = true := by
  dsimp only [t25842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49844_ok,t49845_ok,t49846_ok,t49847_ok,t49848_ok]
  decide +kernel
def t25841 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t25841_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,4,7,0,0,3] [8] [] t25841 = true := by
  decide +kernel
def t25840 : CertTree := (.branch false t49839 [(3,t49840),(5,t49841),(7,t49842),(8,t49843)])
theorem t25840_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,4,0,0,8,3] [] [] t25840 = true := by
  dsimp only [t25840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49839_ok,t49840_ok,t49841_ok,t49842_ok,t49843_ok]
  decide +kernel
def t25839 : CertTree := (.branch false t49834 [(3,t49835),(5,t49836),(7,t49837),(9,t49838)])
theorem t25839_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,4,0,8,0,3] [] [] t25839 = true := by
  dsimp only [t25839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49834_ok,t49835_ok,t49836_ok,t49837_ok,t49838_ok]
  decide +kernel
def t25838 : CertTree := (.conflictDup 1 3 6 8)
theorem t25838_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,4,8,0,0,3] [] [] t25838 = true := by
  decide +kernel
def t25837 : CertTree := (.conflictDup 1 3 5 7)
theorem t25837_ok : checkTreeNode 12 85 9 [1,5,7,0,2,8,4,0,0,0,3] [] [] t25837 = true := by
  decide +kernel
def t25836 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t25836_ok : checkTreeNode 12 85 9 [1,5,7,8,2,0,4,0,0,0,3] [] [] t25836 = true := by
  decide +kernel
def t25835 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t25835_ok : checkTreeNode 12 85 9 [1,5,7,0,2,0,4,0,0,0,3] [8] [] t25835 = true := by
  decide +kernel
def t12731 : CertTree := (.conflictDup 6 8 8 10)
theorem t12731_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,4,7,5,6,3] [] [] t12731 = true := by
  decide +kernel
def t12730 : CertTree := (.conflictDup 4 6 9 11)
theorem t12730_ok : checkTreeNode 12 85 8 [1,0,0,0,2,7,4,0,5,6,3] [] [] t12730 = true := by
  decide +kernel
def t12729 : CertTree := (.conflictDup 3 5 9 11)
theorem t12729_ok : checkTreeNode 12 85 8 [1,0,0,7,2,0,4,0,5,6,3] [] [] t12729 = true := by
  decide +kernel
def t12728 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12728_ok : checkTreeNode 12 85 8 [1,0,7,0,2,0,4,0,5,6,3] [] [] t12728 = true := by
  decide +kernel
def t12727 : CertTree := (.advance 0 2 t25877)
theorem t12727_ok : checkTreeNode 12 85 8 [1,7,0,0,2,0,4,0,5,6,3] [] [] t12727 = true := by
  dsimp only [t12727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25877_ok]
  decide +kernel
def t12726 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12726_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,4,0,5,6,3] [7] [] t12726 = true := by
  decide +kernel
def t12725 : CertTree := (.branch false t25871 [(2,t25872),(3,t25873),(5,t25874),(7,t25875),(9,t25876)])
theorem t12725_ok : checkTreeNode 12 85 8 [1,6,0,0,2,0,4,0,5,0,3] [] [] t12725 = true := by
  dsimp only [t12725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25871_ok,t25872_ok,t25873_ok,t25874_ok,t25875_ok,t25876_ok]
  decide +kernel
def t12724 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12724_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,4,0,7,6,3] [] [] t12724 = true := by
  decide +kernel
def t12723 : CertTree := (.branch false t25866 [(1,t25867),(3,t25868),(5,t25869),(8,t25870)])
theorem t12723_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,4,7,0,6,3] [] [] t12723 = true := by
  dsimp only [t12723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25866_ok,t25867_ok,t25868_ok,t25869_ok,t25870_ok]
  decide +kernel
def t12722 : CertTree := (.conflictDup 4 6 9 11)
theorem t12722_ok : checkTreeNode 12 85 8 [1,0,5,0,2,7,4,0,0,6,3] [] [] t12722 = true := by
  decide +kernel
def t12721 : CertTree := (.conflictDup 3 5 9 11)
theorem t12721_ok : checkTreeNode 12 85 8 [1,0,5,7,2,0,4,0,0,6,3] [] [] t12721 = true := by
  decide +kernel
def t12720 : CertTree := (.advance 0 2 t25865)
theorem t12720_ok : checkTreeNode 12 85 8 [1,7,5,0,2,0,4,0,0,6,3] [] [] t12720 = true := by
  dsimp only [t12720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25865_ok]
  decide +kernel
def t12719 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12719_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,4,0,0,6,3] [7] [] t12719 = true := by
  decide +kernel
def t12718 : CertTree := (.branch false t25859 [(3,t25860),(5,t25861),(7,t25862),(8,t25863),(9,t25864)])
theorem t12718_ok : checkTreeNode 12 85 8 [1,6,5,0,2,0,4,0,0,0,3] [] [] t12718 = true := by
  dsimp only [t12718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25859_ok,t25860_ok,t25861_ok,t25862_ok,t25863_ok,t25864_ok]
  decide +kernel
def t12717 : CertTree := (.branch false t25853 [(2,t25854),(3,t25855),(5,t25856),(7,t25857),(8,t25858)])
theorem t12717_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,4,0,0,7,3] [] [] t12717 = true := by
  dsimp only [t12717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25853_ok,t25854_ok,t25855_ok,t25856_ok,t25857_ok,t25858_ok]
  decide +kernel
def t12716 : CertTree := (.branch false t25847 [(2,t25848),(3,t25849),(5,t25850),(7,t25851),(9,t25852)])
theorem t12716_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,4,0,7,0,3] [] [] t12716 = true := by
  dsimp only [t12716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25847_ok,t25848_ok,t25849_ok,t25850_ok,t25851_ok,t25852_ok]
  decide +kernel
def t12715 : CertTree := (.branch false t25841 [(2,t25842),(3,t25843),(5,t25844),(8,t25845),(9,t25846)])
theorem t12715_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,4,7,0,0,3] [] [] t12715 = true := by
  dsimp only [t12715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25841_ok,t25842_ok,t25843_ok,t25844_ok,t25845_ok,t25846_ok]
  decide +kernel
def t12714 : CertTree := (.dual 9997 [(370,p 0x2ebae5a0e2d061682913c718838c2),(371,p 0x175d3210710830d1c318818c2),(370,p 0xbae890838d1c318818c2),(370,p 0xbae890838b1c318818c2),(371,p 0xbaa890838b1c318818c2)] [])
theorem t12714_ok : checkTreeNode 12 85 8 [1,5,0,0,2,7,4,0,0,0,3] [] [] t12714 = true := by
  decide +kernel
def t12713 : CertTree := (.dual 10005 [(323,p 0x2ebae5a0e4c931441883c618830c2),(645,p 0x2ebae520e44831439882c518828c2),(1290,p 0x2a4a52)] [])
theorem t12713_ok : checkTreeNode 12 85 8 [1,5,0,7,2,0,4,0,0,0,3] [] [] t12713 = true := by
  decide +kernel
def t12712 : CertTree := (.branch false t25835 [(3,t25836),(5,t25837),(7,t25838),(8,t25839),(9,t25840)])
theorem t12712_ok : checkTreeNode 12 85 8 [1,5,7,0,2,0,4,0,0,0,3] [] [] t12712 = true := by
  dsimp only [t12712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25835_ok,t25836_ok,t25837_ok,t25838_ok,t25839_ok,t25840_ok]
  decide +kernel
def t12711 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t12711_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,4,0,0,0,3] [7] [] t12711 = true := by
  decide +kernel
def t5485 : CertTree := (.branch false t12726 [(1,t12727),(2,t12728),(3,t12729),(5,t12730),(7,t12731)])
theorem t5485_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,4,0,5,6,3] [] [] t5485 = true := by
  dsimp only [t5485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12726_ok,t12727_ok,t12728_ok,t12729_ok,t12730_ok,t12731_ok]
  decide +kernel
def t5484 : CertTree := (.dual 10000 [(128,p 0x2e5a922d4816a39324c51e6962882),(577,p 0x2e5a922d4816a39120c51e5962882),(641,p 0xb96a48f1cc51648e1882),(257,p 0xb96a48f1cc51638e1882),(192,p 0xb96a48d18c51638a1082)] [])
theorem t5484_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,4,6,5,0,3] [] [] t5484 = true := by
  decide +kernel
def t5483 : CertTree := (.dual 9999 [(392,p 0x2e5a925cb41c5a0c25052279e3882),(294,p 0x2e5a925cb41c5a0c25051e6922082),(687,p 0x1729491238a1082),(1078,p 0xa52838a1082)] [])
theorem t5483_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,4,0,5,0,3] [] [] t5483 = true := by
  decide +kernel
def t5482 : CertTree := (.dual 10001 [(631,p 0x2e5a925cb41c99062873106962882),(270,p 0x2e5a925ca41c88e62873105962882),(180,p 0x2e5a9254941c78e62873105922082),(721,p 0x2e529218c60a1082)] [])
theorem t5482_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,4,0,5,0,3] [] [] t5482 = true := by
  decide +kernel
def t5481 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5481_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,4,0,5,0,3] [] [] t5481 = true := by
  decide +kernel
def t5480 : CertTree := (.advance 0 2 t12725)
theorem t5480_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,4,0,5,0,3] [] [] t5480 = true := by
  dsimp only [t5480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12725_ok]
  decide +kernel
def t5479 : CertTree := (.dual 48 [(2,p 0x5cb524b96839320c51e6962882),(1,p 0x5cb524b9283911cc51a5922082),(2,p 0x5cb524b9083911cc51a4922082),(3,p 0x5cb524890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t5479_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,4,0,5,0,3] [6] [] t5479 = true := by
  decide +kernel
def t5478 : CertTree := (.branch false t12719 [(1,t12720),(3,t12721),(5,t12722),(7,t12723),(8,t12724)])
theorem t5478_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,4,0,0,6,3] [] [] t5478 = true := by
  dsimp only [t5478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12719_ok,t12720_ok,t12721_ok,t12722_ok,t12723_ok,t12724_ok]
  decide +kernel
def t5477 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5477_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,4,0,6,0,3] [] [] t5477 = true := by
  decide +kernel
def t5476 : CertTree := (.dual 10000 [(909,p 0x2eb96940b49c992628f1883162882),(1364,p 0x2d4a0a1082)] [])
theorem t5476_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,4,6,0,0,3] [] [] t5476 = true := by
  decide +kernel
def t5475 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0614829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t5475_ok : checkTreeNode 12 85 7 [1,0,5,0,2,6,4,0,0,0,3] [] [] t5475 = true := by
  decide +kernel
def t5474 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t5474_ok : checkTreeNode 12 85 7 [1,0,5,6,2,0,4,0,0,0,3] [] [] t5474 = true := by
  decide +kernel
def t5473 : CertTree := (.advance 0 2 t12718)
theorem t5473_ok : checkTreeNode 12 85 7 [1,6,5,0,2,0,4,0,0,0,3] [] [] t5473 = true := by
  dsimp only [t5473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12718_ok]
  decide +kernel
def t5472 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t5472_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,4,0,0,0,3] [6] [] t5472 = true := by
  decide +kernel
def t5471 : CertTree := (.branch false t12711 [(2,t12712),(3,t12713),(5,t12714),(7,t12715),(8,t12716),(9,t12717)])
theorem t5471_ok : checkTreeNode 12 85 7 [1,5,0,0,2,0,4,0,0,0,3] [] [] t5471 = true := by
  dsimp only [t5471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12711_ok,t12712_ok,t12713_ok,t12714_ok,t12715_ok,t12716_ok,t12717_ok]
  decide +kernel
def t1986 : CertTree := (.branch false t5479 [(1,t5480),(2,t5481),(3,t5482),(5,t5483),(7,t5484),(9,t5485)])
theorem t1986_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,4,0,5,0,3] [] [] t1986 = true := by
  dsimp only [t1986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5479_ok,t5480_ok,t5481_ok,t5482_ok,t5483_ok,t5484_ok,t5485_ok]
  decide +kernel
def t1985 : CertTree := (.dual 10002 [(57,p 0x5d72d281693972cc5228a24082),(227,p 0x5d72d2816939324c51e6962882),(398,p 0x5d72d2816939324c51e5962882),(227,p 0x5d72d2816939320c51e5962882),(114,p 0x5a9418c61238a1082),(966,p 0xb52838a1082),(113,p 0x2d4a0a1082)] [])
theorem t1985_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,4,5,0,0,3] [] [] t1985 = true := by
  decide +kernel
def t1984 : CertTree := (.dual 10003 [(365,p 0x5d75cb41c5a0c29052279a3082),(208,p 0x5d75c941c4a0c21051e69a3082),(104,p 0x2eba6420e21061a48e1882),(469,p 0x5d725081a38e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t1984_ok : checkTreeNode 12 85 6 [1,0,0,0,2,5,4,0,0,0,3] [] [] t1984 = true := by
  decide +kernel
def t1983 : CertTree := (.dual 10000 [(75,p 0x5d75cb41c990628831079a3082),(634,p 0x5d75cb41c89062883106962882),(261,p 0x5d75ca41c88e62873106962882),(37,p 0x175c842078e628631048a1082),(336,p 0x2e525218c60a1082),(672,p 0x1725290a1082)] [])
theorem t1983_ok : checkTreeNode 12 85 6 [1,0,0,5,2,0,4,0,0,0,3] [] [] t1983 = true := by
  decide +kernel
def t1982 : CertTree := (.branch false t5472 [(1,t5473),(3,t5474),(5,t5475),(7,t5476),(8,t5477),(9,t5478)])
theorem t1982_ok : checkTreeNode 12 85 6 [1,0,5,0,2,0,4,0,0,0,3] [] [] t1982 = true := by
  dsimp only [t1982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5472_ok,t5473_ok,t5474_ok,t5475_ok,t5476_ok,t5477_ok,t5478_ok]
  decide +kernel
def t1981 : CertTree := (.advance 0 2 t5471)
theorem t1981_ok : checkTreeNode 12 85 6 [1,5,0,0,2,0,4,0,0,0,3] [] [] t1981 = true := by
  dsimp only [t1981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5471_ok]
  decide +kernel
end Pure12L85
