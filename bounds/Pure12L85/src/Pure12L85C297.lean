import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205258 : CertTree := (.conflictDup 4 7 7 10)
theorem t205258_ok : checkTreeNode 12 85 15 [1,8,0,13,3,4,14,6,5,10,2] [] [] t205258 = true := by
  decide +kernel
def t205257 : CertTree := (.conflictDup 0 3 7 11)
theorem t205257_ok : checkTreeNode 12 85 15 [1,8,14,13,3,4,0,6,5,10,2] [] [] t205257 = true := by
  decide +kernel
def t205256 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205256_ok : checkTreeNode 12 85 15 [1,8,0,13,3,4,0,6,5,10,2] [14] [] t205256 = true := by
  decide +kernel
def t194642 : CertTree := (.conflictDup 5 7 8 11)
theorem t194642_ok : checkTreeNode 12 85 14 [1,8,0,0,3,4,13,6,5,10,2] [] [] t194642 = true := by
  decide +kernel
def t194641 : CertTree := (.branch false t205256 [(2,t205257),(6,t205258)])
theorem t194641_ok : checkTreeNode 12 85 14 [1,8,0,13,3,4,0,6,5,10,2] [] [] t194641 = true := by
  dsimp only [t194641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205256_ok,t205257_ok,t205258_ok]
  decide +kernel
def t194640 : CertTree := (.conflictDup 1 3 7 10)
theorem t194640_ok : checkTreeNode 12 85 14 [1,8,13,0,3,4,0,6,5,10,2] [] [] t194640 = true := by
  decide +kernel
def t194639 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t194639_ok : checkTreeNode 12 85 14 [1,8,0,0,3,4,0,6,5,10,2] [13] [] t194639 = true := by
  decide +kernel
def t173161 : CertTree := (.branch false t194639 [(2,t194640),(3,t194641),(6,t194642)])
theorem t173161_ok : checkTreeNode 12 85 13 [1,8,0,0,3,4,0,6,5,10,2] [] [] t173161 = true := by
  dsimp only [t173161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194639_ok,t194640_ok,t194641_ok,t194642_ok]
  decide +kernel
def t138959 : CertTree := (.advance 9 11 t173161)
theorem t138959_ok : checkTreeNode 12 85 12 [1,8,0,0,3,4,0,6,5,10,2] [] [] t138959 = true := by
  dsimp only [t138959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173161_ok]
  decide +kernel
def t138958 : CertTree := (.conflictDup 7 9 9 11)
theorem t138958_ok : checkTreeNode 12 85 12 [1,9,6,0,3,4,0,8,5,11,2] [] [] t138958 = true := by
  decide +kernel
def t138957 : CertTree := (.conflictDup 1 3 5 7)
theorem t138957_ok : checkTreeNode 12 85 12 [1,9,6,0,3,4,11,8,5,0,2] [] [] t138957 = true := by
  decide +kernel
def t138956 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t138956_ok : checkTreeNode 12 85 12 [1,9,6,11,3,4,0,8,5,0,2] [] [] t138956 = true := by
  decide +kernel
def t138955 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t138955_ok : checkTreeNode 12 85 12 [1,9,6,0,3,4,0,8,5,0,2] [11] [] t138955 = true := by
  decide +kernel
def t100195 : CertTree := (.advance 7 9 t138959)
theorem t100195_ok : checkTreeNode 12 85 11 [1,8,0,0,3,4,0,6,5,10,2] [] [] t100195 = true := by
  dsimp only [t100195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138959_ok]
  decide +kernel
def t100194 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t100194_ok : checkTreeNode 12 85 11 [1,8,0,0,3,4,10,6,5,0,2] [] [] t100194 = true := by
  decide +kernel
def t100193 : CertTree := (.dual 9996 [(208,p 0xb96a48b520b96730b39449c834618830c2),(625,p 0xb96a48b520992730939439c834618830c2),(1875,p 0x5a94)] [])
theorem t100193_ok : checkTreeNode 12 85 11 [1,8,0,10,3,4,0,6,5,0,2] [] [] t100193 = true := by
  decide +kernel
def t100192 : CertTree := (.dual 10000 [(556,p 0xb96a48b520992730939468c41852082902),(555,p 0xb96a48b520992730939468c41842082102),(3333,p 0x5294)] [])
theorem t100192_ok : checkTreeNode 12 85 11 [1,8,10,0,3,4,0,6,5,0,2] [] [] t100192 = true := by
  decide +kernel
def t100191 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t100191_ok : checkTreeNode 12 85 11 [1,8,0,0,3,4,0,6,5,0,2] [10] [] t100191 = true := by
  decide +kernel
def t100190 : CertTree := (.branch false t138955 [(3,t138956),(6,t138957),(9,t138958)])
theorem t100190_ok : checkTreeNode 12 85 11 [1,9,6,0,3,4,0,8,5,0,2] [] [] t100190 = true := by
  dsimp only [t100190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138955_ok,t138956_ok,t138957_ok,t138958_ok]
  decide +kernel
def t100189 : CertTree := (.conflictDup 0 3 8 10)
theorem t100189_ok : checkTreeNode 12 85 11 [1,8,6,0,3,4,0,0,5,10,2] [] [] t100189 = true := by
  decide +kernel
def t100188 : CertTree := (.conflictDup 0 3 7 9)
theorem t100188_ok : checkTreeNode 12 85 11 [1,8,6,0,3,4,0,10,5,0,2] [] [] t100188 = true := by
  decide +kernel
def t100187 : CertTree := (.conflictDup 1 3 5 7)
theorem t100187_ok : checkTreeNode 12 85 11 [1,8,6,0,3,4,10,0,5,0,2] [] [] t100187 = true := by
  decide +kernel
def t100186 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t100186_ok : checkTreeNode 12 85 11 [1,8,6,10,3,4,0,0,5,0,2] [] [] t100186 = true := by
  decide +kernel
def t100185 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t100185_ok : checkTreeNode 12 85 11 [1,8,6,0,3,4,0,0,5,0,2] [10] [] t100185 = true := by
  decide +kernel
def t62252 : CertTree := (.branch false t100191 [(2,t100192),(3,t100193),(6,t100194),(9,t100195)])
theorem t62252_ok : checkTreeNode 12 85 10 [1,8,0,0,3,4,0,6,5,0,2] [] [] t62252 = true := by
  dsimp only [t62252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100191_ok,t100192_ok,t100193_ok,t100194_ok,t100195_ok]
  decide +kernel
def t62251 : CertTree := (.dual 10 [(1,p 0x1320e60e728d14830e1882),(1,p 0x111ce60e728d14830e1882),(1,p 0xa1082)] [])
theorem t62251_ok : checkTreeNode 12 85 10 [1,0,6,0,3,4,0,9,5,8,2] [] [] t62251 = true := by
  decide +kernel
def t62250 : CertTree := (.conflictDup 5 7 8 10)
theorem t62250_ok : checkTreeNode 12 85 10 [1,0,6,0,3,4,9,0,5,8,2] [] [] t62250 = true := by
  decide +kernel
def t62249 : CertTree := (.conflictDup 2 4 8 11)
theorem t62249_ok : checkTreeNode 12 85 10 [1,0,6,9,3,4,0,0,5,8,2] [] [] t62249 = true := by
  decide +kernel
def t62248 : CertTree := (.conflictDup 0 2 9 11)
theorem t62248_ok : checkTreeNode 12 85 10 [1,9,6,0,3,4,0,0,5,8,2] [] [] t62248 = true := by
  decide +kernel
def t62247 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t62247_ok : checkTreeNode 12 85 10 [1,0,6,0,3,4,0,0,5,8,2] [9] [] t62247 = true := by
  decide +kernel
def t62246 : CertTree := (.dual 10 [(1,p 0x1320e60e728d14830e1882),(1,p 0x111ce60e728d14830e1882),(1,p 0xa1082)] [])
theorem t62246_ok : checkTreeNode 12 85 10 [1,0,6,0,3,4,0,8,5,9,2] [] [] t62246 = true := by
  decide +kernel
def t62245 : CertTree := (.conflictDup 5 7 7 9)
theorem t62245_ok : checkTreeNode 12 85 10 [1,0,6,0,3,4,9,8,5,0,2] [] [] t62245 = true := by
  decide +kernel
def t62244 : CertTree := (.dual 48 [(2,p 0x5cb5245a905c939841ca1ce4162882),(1,p 0x2e5a922d482641cc1ce5122082),(2,p 0x2e5a922d482241cc1ce5122082),(3,p 0xb96a4911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t62244_ok : checkTreeNode 12 85 10 [1,0,6,9,3,4,0,8,5,0,2] [] [] t62244 = true := by
  decide +kernel
def t62243 : CertTree := (.advance 0 2 t100190)
theorem t62243_ok : checkTreeNode 12 85 10 [1,9,6,0,3,4,0,8,5,0,2] [] [] t62243 = true := by
  dsimp only [t62243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100190_ok]
  decide +kernel
def t62242 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t62242_ok : checkTreeNode 12 85 10 [1,0,6,0,3,4,0,8,5,0,2] [9] [] t62242 = true := by
  decide +kernel
def t62241 : CertTree := (.branch false t100185 [(3,t100186),(6,t100187),(7,t100188),(9,t100189)])
theorem t62241_ok : checkTreeNode 12 85 10 [1,8,6,0,3,4,0,0,5,0,2] [] [] t62241 = true := by
  dsimp only [t62241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100185_ok,t100186_ok,t100187_ok,t100188_ok,t100189_ok]
  decide +kernel
def t33110 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a48e1882)] [])
theorem t33110_ok : checkTreeNode 12 85 9 [1,0,0,0,3,4,0,6,5,8,2] [] [] t33110 = true := by
  decide +kernel
def t33109 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d471e6962882),(1,p 0x2e5a922d481a5922082),(2,p 0x2e5a922d481a4922082),(3,p 0x172d491638e1882),(1,p 0x5a9410840a1082)] [])
theorem t33109_ok : checkTreeNode 12 85 9 [1,0,0,0,3,4,8,6,5,0,2] [] [] t33109 = true := by
  decide +kernel
def t33108 : CertTree := (.conflictDup 3 5 7 9)
theorem t33108_ok : checkTreeNode 12 85 9 [1,0,0,8,3,4,0,6,5,0,2] [] [] t33108 = true := by
  decide +kernel
def t33107 : CertTree := (.dual 16 [(1,p 0x172d4916a41324e612728d1883162882),(1,p 0x172d4916a41320e610728d18830e1882),(2,p 0x2d4a0a1082)] [])
theorem t33107_ok : checkTreeNode 12 85 9 [1,0,8,0,3,4,0,6,5,0,2] [] [] t33107 = true := by
  decide +kernel
def t33106 : CertTree := (.advance 0 2 t62252)
theorem t33106_ok : checkTreeNode 12 85 9 [1,8,0,0,3,4,0,6,5,0,2] [] [] t33106 = true := by
  dsimp only [t33106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62252_ok]
  decide +kernel
def t33105 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc20e51e6962882),(1,p 0x2e5a922d482641cc1ce51a5922082),(2,p 0x2e5a922d482241cc1ce51a4922082),(3,p 0xb96a4911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t33105_ok : checkTreeNode 12 85 9 [1,0,0,0,3,4,0,6,5,0,2] [8] [] t33105 = true := by
  decide +kernel
def t33104 : CertTree := (.branch false t62247 [(1,t62248),(3,t62249),(6,t62250),(7,t62251)])
theorem t33104_ok : checkTreeNode 12 85 9 [1,0,6,0,3,4,0,0,5,8,2] [] [] t33104 = true := by
  dsimp only [t33104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62247_ok,t62248_ok,t62249_ok,t62250_ok,t62251_ok]
  decide +kernel
def t33103 : CertTree := (.branch false t62242 [(1,t62243),(3,t62244),(6,t62245),(9,t62246)])
theorem t33103_ok : checkTreeNode 12 85 9 [1,0,6,0,3,4,0,8,5,0,2] [] [] t33103 = true := by
  dsimp only [t33103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62242_ok,t62243_ok,t62244_ok,t62245_ok,t62246_ok]
  decide +kernel
def t33102 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t33102_ok : checkTreeNode 12 85 9 [1,0,6,0,3,4,8,0,5,0,2] [] [] t33102 = true := by
  decide +kernel
def t33101 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t33101_ok : checkTreeNode 12 85 9 [1,0,6,8,3,4,0,0,5,0,2] [] [] t33101 = true := by
  decide +kernel
def t33100 : CertTree := (.advance 0 2 t62241)
theorem t33100_ok : checkTreeNode 12 85 9 [1,8,6,0,3,4,0,0,5,0,2] [] [] t33100 = true := by
  dsimp only [t33100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62241_ok]
  decide +kernel
def t33099 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t33099_ok : checkTreeNode 12 85 9 [1,0,6,0,3,4,0,0,5,0,2] [8] [] t33099 = true := by
  decide +kernel
def t16588 : CertTree := (.branch false t33105 [(1,t33106),(2,t33107),(3,t33108),(6,t33109),(9,t33110)])
theorem t16588_ok : checkTreeNode 12 85 8 [1,0,0,0,3,4,0,6,5,0,2] [] [] t16588 = true := by
  dsimp only [t16588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33105_ok,t33106_ok,t33107_ok,t33108_ok,t33109_ok,t33110_ok]
  decide +kernel
def t16587 : CertTree := (.branch false t33099 [(1,t33100),(3,t33101),(6,t33102),(7,t33103),(9,t33104)])
theorem t16587_ok : checkTreeNode 12 85 8 [1,0,6,0,3,4,0,0,5,0,2] [] [] t16587 = true := by
  dsimp only [t16587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33099_ok,t33100_ok,t33101_ok,t33102_ok,t33103_ok,t33104_ok]
  decide +kernel
def t7690 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce51a58e1882),(1666,p 0x44f1ce61238a1082)] [])
theorem t7690_ok : checkTreeNode 12 85 7 [1,0,0,0,3,4,0,0,5,6,2] [] [] t7690 = true := by
  decide +kernel
def t7689 : CertTree := (.advance 4 6 t16588)
theorem t7689_ok : checkTreeNode 12 85 7 [1,0,0,0,3,4,0,6,5,0,2] [] [] t7689 = true := by
  dsimp only [t7689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16588_ok]
  decide +kernel
def t7688 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t7688_ok : checkTreeNode 12 85 7 [1,0,0,0,3,4,6,0,5,0,2] [] [] t7688 = true := by
  decide +kernel
def t7687 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t7687_ok : checkTreeNode 12 85 7 [1,0,0,6,3,4,0,0,5,0,2] [] [] t7687 = true := by
  decide +kernel
def t7686 : CertTree := (.advance 4 6 t16587)
theorem t7686_ok : checkTreeNode 12 85 7 [1,0,6,0,3,4,0,0,5,0,2] [] [] t7686 = true := by
  dsimp only [t7686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16587_ok]
  decide +kernel
def t7685 : CertTree := (.conflictDup 0 2 4 6)
theorem t7685_ok : checkTreeNode 12 85 7 [1,6,0,0,3,4,0,0,5,0,2] [] [] t7685 = true := by
  decide +kernel
def t7684 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc20e51e6962882),(1,p 0x5cb524ba641cc1ce51a5922082),(2,p 0x5cb524ba241cc1ce51a4922082),(3,p 0x2e5a924511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t7684_ok : checkTreeNode 12 85 7 [1,0,0,0,3,4,0,0,5,0,2] [6] [] t7684 = true := by
  decide +kernel
def t2978 : CertTree := (.dual 48 [(2,p 0xbaeb96839320c51e6962882),(1,p 0xbaeb9283911cc51a5922082),(2,p 0xbaeb9083911cc51a4922082),(3,p 0xbae890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t2978_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,4,0,0,0,2] [5] [] t2978 = true := by
  decide +kernel
def t2977 : CertTree := (.conflictDup 4 6 9 11)
theorem t2977_ok : checkTreeNode 12 85 6 [1,0,0,0,3,4,0,0,0,5,2] [] [] t2977 = true := by
  decide +kernel
def t2976 : CertTree := (.branch false t7684 [(1,t7685),(2,t7686),(3,t7687),(6,t7688),(7,t7689),(9,t7690)])
theorem t2976_ok : checkTreeNode 12 85 6 [1,0,0,0,3,4,0,0,5,0,2] [] [] t2976 = true := by
  dsimp only [t2976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7684_ok,t7685_ok,t7686_ok,t7687_ok,t7688_ok,t7689_ok,t7690_ok]
  decide +kernel
end Pure12L85
