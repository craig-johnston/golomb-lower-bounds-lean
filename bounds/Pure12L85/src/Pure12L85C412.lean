import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211257 : CertTree := (.conflictDup 1 4 7 11)
theorem t211257_ok : checkTreeNode 12 85 21 [3,4,5,20,1,14,8,10,6,11,2] [] [] t211257 = true := by
  decide +kernel
def t211256 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211256_ok : checkTreeNode 12 85 21 [3,4,5,0,1,14,8,10,6,11,2] [20] [] t211256 = true := by
  decide +kernel
def t211251 : CertTree := (.branch false t211256 [(3,t211257)])
theorem t211251_ok : checkTreeNode 12 85 20 [3,4,5,0,1,14,8,10,6,11,2] [] [] t211251 = true := by
  dsimp only [t211251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211256_ok,t211257_ok]
  decide +kernel
def t211212 : CertTree := (.advance 8 11 t211251)
theorem t211212_ok : checkTreeNode 12 85 19 [3,4,5,0,1,14,8,10,6,11,2] [] [] t211212 = true := by
  dsimp only [t211212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211251_ok]
  decide +kernel
def t211123 : CertTree := (.advance 6 8 t211212)
theorem t211123_ok : checkTreeNode 12 85 18 [3,4,5,0,1,14,8,10,6,11,2] [] [] t211123 = true := by
  dsimp only [t211123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211212_ok]
  decide +kernel
def t211122 : CertTree := (.conflictDup 1 3 7 11)
theorem t211122_ok : checkTreeNode 12 85 18 [2,6,17,9,1,12,14,5,11,4,3] [] [] t211122 = true := by
  decide +kernel
def t211121 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211121_ok : checkTreeNode 12 85 18 [2,6,0,9,1,12,14,5,11,4,3] [17] [] t211121 = true := by
  decide +kernel
def t210915 : CertTree := (.advance 8 10 t211123)
theorem t210915_ok : checkTreeNode 12 85 17 [3,4,5,0,1,14,8,10,6,11,2] [] [] t210915 = true := by
  dsimp only [t210915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211123_ok]
  decide +kernel
def t210912 : CertTree := (.branch false t211121 [(2,t211122)])
theorem t210912_ok : checkTreeNode 12 85 17 [2,6,0,9,1,12,14,5,11,4,3] [] [] t210912 = true := by
  dsimp only [t210912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211121_ok,t211122_ok]
  decide +kernel
def t210176 : CertTree := (.advance 7 9 t210915)
theorem t210176_ok : checkTreeNode 12 85 16 [3,4,5,0,1,14,8,10,6,11,2] [] [] t210176 = true := by
  dsimp only [t210176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210915_ok]
  decide +kernel
def t210170 : CertTree := (.conflictDup 2 6 6 10)
theorem t210170_ok : checkTreeNode 12 85 16 [2,6,15,11,1,9,14,5,13,4,3] [] [] t210170 = true := by
  decide +kernel
def t210169 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210169_ok : checkTreeNode 12 85 16 [2,6,0,11,1,9,14,5,13,4,3] [15] [] t210169 = true := by
  decide +kernel
def t210168 : CertTree := (.advance 7 9 t210912)
theorem t210168_ok : checkTreeNode 12 85 16 [2,6,0,9,1,12,14,5,11,4,3] [] [] t210168 = true := by
  dsimp only [t210168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210912_ok]
  decide +kernel
def t207924 : CertTree := (.advance 4 6 t210176)
theorem t207924_ok : checkTreeNode 12 85 15 [3,4,5,0,1,14,8,10,6,11,2] [] [] t207924 = true := by
  dsimp only [t207924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210176_ok]
  decide +kernel
def t207923 : CertTree := (.conflictDup 2 4 8 11)
theorem t207923_ok : checkTreeNode 12 85 15 [3,4,5,14,1,0,8,10,6,11,2] [] [] t207923 = true := by
  decide +kernel
def t207922 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207922_ok : checkTreeNode 12 85 15 [3,4,5,0,1,0,8,10,6,11,2] [14] [] t207922 = true := by
  decide +kernel
def t207921 : CertTree := (.conflictDup 4 7 8 11)
theorem t207921_ok : checkTreeNode 12 85 15 [3,4,5,0,1,14,6,10,8,11,2] [] [] t207921 = true := by
  decide +kernel
def t207920 : CertTree := (.conflictDup 2 4 8 10)
theorem t207920_ok : checkTreeNode 12 85 15 [3,4,5,14,1,0,6,10,8,11,2] [] [] t207920 = true := by
  decide +kernel
def t207919 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207919_ok : checkTreeNode 12 85 15 [3,4,5,0,1,0,6,10,8,11,2] [14] [] t207919 = true := by
  decide +kernel
def t207902 : CertTree := (.conflictDup 5 7 7 11)
theorem t207902_ok : checkTreeNode 12 85 15 [2,6,0,12,1,9,14,5,11,4,3] [] [] t207902 = true := by
  decide +kernel
def t207901 : CertTree := (.conflictDup 1 3 7 10)
theorem t207901_ok : checkTreeNode 12 85 15 [2,6,14,12,1,9,0,5,11,4,3] [] [] t207901 = true := by
  decide +kernel
def t207900 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207900_ok : checkTreeNode 12 85 15 [2,6,0,12,1,9,0,5,11,4,3] [14] [] t207900 = true := by
  decide +kernel
def t207899 : CertTree := (.conflictDup 4 7 8 11)
theorem t207899_ok : checkTreeNode 12 85 15 [2,6,0,12,1,9,11,5,14,4,3] [] [] t207899 = true := by
  decide +kernel
def t207898 : CertTree := (.conflictDup 1 3 5 7)
theorem t207898_ok : checkTreeNode 12 85 15 [2,6,14,12,1,9,11,5,0,4,3] [] [] t207898 = true := by
  decide +kernel
def t207897 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207897_ok : checkTreeNode 12 85 15 [2,6,0,12,1,9,11,5,0,4,3] [14] [] t207897 = true := by
  decide +kernel
def t207896 : CertTree := (.branch false t210169 [(2,t210170)])
theorem t207896_ok : checkTreeNode 12 85 15 [2,6,0,11,1,9,14,5,13,4,3] [] [] t207896 = true := by
  dsimp only [t207896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210169_ok,t210170_ok]
  decide +kernel
def t207895 : CertTree := (.conflictDup 1 3 8 11)
theorem t207895_ok : checkTreeNode 12 85 15 [2,6,14,11,1,9,0,5,13,4,3] [] [] t207895 = true := by
  decide +kernel
def t207894 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207894_ok : checkTreeNode 12 85 15 [2,6,0,11,1,9,0,5,13,4,3] [14] [] t207894 = true := by
  decide +kernel
def t207893 : CertTree := (.conflictDup 3 6 8 11)
theorem t207893_ok : checkTreeNode 12 85 15 [2,6,0,11,1,9,13,5,14,4,3] [] [] t207893 = true := by
  decide +kernel
def t207892 : CertTree := (.conflictDup 0 3 5 7)
theorem t207892_ok : checkTreeNode 12 85 15 [2,6,14,11,1,9,13,5,0,4,3] [] [] t207892 = true := by
  decide +kernel
def t207891 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207891_ok : checkTreeNode 12 85 15 [2,6,0,11,1,9,13,5,0,4,3] [14] [] t207891 = true := by
  decide +kernel
def t207890 : CertTree := (.advance 8 10 t210168)
theorem t207890_ok : checkTreeNode 12 85 15 [2,6,0,9,1,12,14,5,11,4,3] [] [] t207890 = true := by
  dsimp only [t207890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210168_ok]
  decide +kernel
def t207889 : CertTree := (.conflictDup 2 4 7 11)
theorem t207889_ok : checkTreeNode 12 85 15 [2,6,14,9,1,12,0,5,11,4,3] [] [] t207889 = true := by
  decide +kernel
def t207888 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207888_ok : checkTreeNode 12 85 15 [2,6,0,9,1,12,0,5,11,4,3] [14] [] t207888 = true := by
  decide +kernel
def t207887 : CertTree := (.conflictDup 5 7 7 11)
theorem t207887_ok : checkTreeNode 12 85 15 [2,6,0,9,1,11,14,5,13,4,3] [] [] t207887 = true := by
  decide +kernel
def t207886 : CertTree := (.conflictDup 1 3 8 11)
theorem t207886_ok : checkTreeNode 12 85 15 [2,6,14,9,1,11,0,5,13,4,3] [] [] t207886 = true := by
  decide +kernel
def t207885 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207885_ok : checkTreeNode 12 85 15 [2,6,0,9,1,11,0,5,13,4,3] [14] [] t207885 = true := by
  decide +kernel
def t201274 : CertTree := (.conflictDup 6 8 8 11)
theorem t201274_ok : checkTreeNode 12 85 14 [3,4,11,0,1,5,13,9,12,8,2] [] [] t201274 = true := by
  decide +kernel
def t201273 : CertTree := (.conflictDup 0 4 7 11)
theorem t201273_ok : checkTreeNode 12 85 14 [3,4,11,13,1,5,0,9,12,8,2] [] [] t201273 = true := by
  decide +kernel
def t201272 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t201272_ok : checkTreeNode 12 85 14 [3,4,11,0,1,5,0,9,12,8,2] [13] [] t201272 = true := by
  decide +kernel
def t201271 : CertTree := (.branch false t207922 [(3,t207923),(5,t207924)])
theorem t201271_ok : checkTreeNode 12 85 14 [3,4,5,0,1,0,8,10,6,11,2] [] [] t201271 = true := by
  dsimp only [t201271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207922_ok,t207923_ok,t207924_ok]
  decide +kernel
def t201270 : CertTree := (.branch false t207919 [(3,t207920),(5,t207921)])
theorem t201270_ok : checkTreeNode 12 85 14 [3,4,5,0,1,0,6,10,8,11,2] [] [] t201270 = true := by
  dsimp only [t201270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207919_ok,t207920_ok,t207921_ok]
  decide +kernel
def t201245 : CertTree := (.conflictDup 5 7 8 11)
theorem t201245_ok : checkTreeNode 12 85 14 [2,6,10,0,1,11,9,5,13,4,3] [] [] t201245 = true := by
  decide +kernel
def t201244 : CertTree := (.conflictDup 3 5 6 8)
theorem t201244_ok : checkTreeNode 12 85 14 [2,6,10,13,1,11,9,5,0,4,3] [] [] t201244 = true := by
  decide +kernel
def t201243 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201243_ok : checkTreeNode 12 85 14 [2,6,10,0,1,11,9,5,0,4,3] [13] [] t201243 = true := by
  decide +kernel
def t201242 : CertTree := (.branch false t207900 [(2,t207901),(6,t207902)])
theorem t201242_ok : checkTreeNode 12 85 14 [2,6,0,12,1,9,0,5,11,4,3] [] [] t201242 = true := by
  dsimp only [t201242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207900_ok,t207901_ok,t207902_ok]
  decide +kernel
def t201241 : CertTree := (.branch false t207897 [(2,t207898),(8,t207899)])
theorem t201241_ok : checkTreeNode 12 85 14 [2,6,0,12,1,9,11,5,0,4,3] [] [] t201241 = true := by
  dsimp only [t201241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207897_ok,t207898_ok,t207899_ok]
  decide +kernel
def t201240 : CertTree := (.branch false t207894 [(2,t207895),(6,t207896)])
theorem t201240_ok : checkTreeNode 12 85 14 [2,6,0,11,1,9,0,5,13,4,3] [] [] t201240 = true := by
  dsimp only [t201240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207894_ok,t207895_ok,t207896_ok]
  decide +kernel
def t201239 : CertTree := (.branch false t207891 [(2,t207892),(8,t207893)])
theorem t201239_ok : checkTreeNode 12 85 14 [2,6,0,11,1,9,13,5,0,4,3] [] [] t201239 = true := by
  dsimp only [t201239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207891_ok,t207892_ok,t207893_ok]
  decide +kernel
def t201238 : CertTree := (.conflictDup 0 3 3 6)
theorem t201238_ok : checkTreeNode 12 85 14 [2,6,13,11,1,9,0,5,0,4,3] [] [] t201238 = true := by
  decide +kernel
def t201237 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201237_ok : checkTreeNode 12 85 14 [2,6,0,11,1,9,0,5,0,4,3] [13] [] t201237 = true := by
  decide +kernel
def t201236 : CertTree := (.branch false t207888 [(2,t207889),(6,t207890)])
theorem t201236_ok : checkTreeNode 12 85 14 [2,6,0,9,1,12,0,5,11,4,3] [] [] t201236 = true := by
  dsimp only [t201236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207888_ok,t207889_ok,t207890_ok]
  decide +kernel
def t201235 : CertTree := (.branch false t207885 [(2,t207886),(6,t207887)])
theorem t201235_ok : checkTreeNode 12 85 14 [2,6,0,9,1,11,0,5,13,4,3] [] [] t201235 = true := by
  dsimp only [t201235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207885_ok,t207886_ok,t207887_ok]
  decide +kernel
def t201234 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e34518828c2)] [])
theorem t201234_ok : checkTreeNode 12 85 14 [2,6,0,9,1,11,13,5,0,4,3] [] [] t201234 = true := by
  decide +kernel
def t201233 : CertTree := (.conflictDup 0 3 3 6)
theorem t201233_ok : checkTreeNode 12 85 14 [2,6,13,9,1,11,0,5,0,4,3] [] [] t201233 = true := by
  decide +kernel
def t201232 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201232_ok : checkTreeNode 12 85 14 [2,6,0,9,1,11,0,5,0,4,3] [13] [] t201232 = true := by
  decide +kernel
def t185849 : CertTree := (.conflictDup 6 8 8 11)
theorem t185849_ok : checkTreeNode 12 85 13 [3,4,0,0,1,5,12,9,11,8,2] [] [] t185849 = true := by
  decide +kernel
def t185848 : CertTree := (.dual 9998 [(833,p 0x990730839439c834618830c2),(3334,p 0x39ce)] [])
theorem t185848_ok : checkTreeNode 12 85 13 [3,4,0,12,1,5,0,9,11,8,2] [] [] t185848 = true := by
  decide +kernel
def t185847 : CertTree := (.conflictDup 0 3 8 10)
theorem t185847_ok : checkTreeNode 12 85 13 [3,4,12,0,1,5,0,9,11,8,2] [] [] t185847 = true := by
  decide +kernel
def t185846 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185846_ok : checkTreeNode 12 85 13 [3,4,0,0,1,5,0,9,11,8,2] [12] [] t185846 = true := by
  decide +kernel
def t185845 : CertTree := (.branch false t201272 [(3,t201273),(6,t201274)])
theorem t185845_ok : checkTreeNode 12 85 13 [3,4,11,0,1,5,0,9,12,8,2] [] [] t185845 = true := by
  dsimp only [t185845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201272_ok,t201273_ok,t201274_ok]
  decide +kernel
def t185844 : CertTree := (.conflictDup 0 3 4 7)
theorem t185844_ok : checkTreeNode 12 85 13 [3,4,11,0,1,5,12,9,0,8,2] [] [] t185844 = true := by
  decide +kernel
def t185843 : CertTree := (.conflictDup 0 3 3 6)
theorem t185843_ok : checkTreeNode 12 85 13 [3,4,11,12,1,5,0,9,0,8,2] [] [] t185843 = true := by
  decide +kernel
def t185842 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185842_ok : checkTreeNode 12 85 13 [3,4,11,0,1,5,0,9,0,8,2] [12] [] t185842 = true := by
  decide +kernel
def t185841 : CertTree := (.advance 9 11 t201271)
theorem t185841_ok : checkTreeNode 12 85 13 [3,4,5,0,1,0,8,10,6,11,2] [] [] t185841 = true := by
  dsimp only [t185841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201271_ok]
  decide +kernel
def t185840 : CertTree := (.advance 9 11 t201270)
theorem t185840_ok : checkTreeNode 12 85 13 [3,4,5,0,1,0,6,10,8,11,2] [] [] t185840 = true := by
  dsimp only [t185840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201270_ok]
  decide +kernel
def t185749 : CertTree := (.conflictDup 5 7 8 11)
theorem t185749_ok : checkTreeNode 12 85 13 [2,6,0,0,1,10,9,5,12,4,3] [] [] t185749 = true := by
  decide +kernel
def t185748 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t185748_ok : checkTreeNode 12 85 13 [2,6,0,12,1,10,9,5,0,4,3] [] [] t185748 = true := by
  decide +kernel
def t185747 : CertTree := (.conflictDup 0 3 4 7)
theorem t185747_ok : checkTreeNode 12 85 13 [2,6,12,0,1,10,9,5,0,4,3] [] [] t185747 = true := by
  decide +kernel
def t185746 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185746_ok : checkTreeNode 12 85 13 [2,6,0,0,1,10,9,5,0,4,3] [12] [] t185746 = true := by
  decide +kernel
def t185745 : CertTree := (.branch false t201243 [(3,t201244),(8,t201245)])
theorem t185745_ok : checkTreeNode 12 85 13 [2,6,10,0,1,11,9,5,0,4,3] [] [] t185745 = true := by
  dsimp only [t185745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201243_ok,t201244_ok,t201245_ok]
  decide +kernel
def t185744 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t185744_ok : checkTreeNode 12 85 13 [2,6,0,0,1,9,12,5,11,4,3] [] [] t185744 = true := by
  decide +kernel
def t185743 : CertTree := (.advance 3 5 t201242)
theorem t185743_ok : checkTreeNode 12 85 13 [2,6,0,12,1,9,0,5,11,4,3] [] [] t185743 = true := by
  dsimp only [t185743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201242_ok]
  decide +kernel
def t185742 : CertTree := (.conflictDup 1 3 8 11)
theorem t185742_ok : checkTreeNode 12 85 13 [2,6,12,0,1,9,0,5,11,4,3] [] [] t185742 = true := by
  decide +kernel
def t185741 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185741_ok : checkTreeNode 12 85 13 [2,6,0,0,1,9,0,5,11,4,3] [12] [] t185741 = true := by
  decide +kernel
def t185740 : CertTree := (.conflictDup 6 8 8 10)
theorem t185740_ok : checkTreeNode 12 85 13 [2,6,0,0,1,9,11,5,12,4,3] [] [] t185740 = true := by
  decide +kernel
def t185739 : CertTree := (.advance 3 5 t201241)
theorem t185739_ok : checkTreeNode 12 85 13 [2,6,0,12,1,9,11,5,0,4,3] [] [] t185739 = true := by
  dsimp only [t185739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201241_ok]
  decide +kernel
def t185738 : CertTree := (.conflictDup 0 3 5 7)
theorem t185738_ok : checkTreeNode 12 85 13 [2,6,12,0,1,9,11,5,0,4,3] [] [] t185738 = true := by
  decide +kernel
def t185737 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185737_ok : checkTreeNode 12 85 13 [2,6,0,0,1,9,11,5,0,4,3] [12] [] t185737 = true := by
  decide +kernel
def t185736 : CertTree := (.branch false t201237 [(2,t201238),(6,t201239),(8,t201240)])
theorem t185736_ok : checkTreeNode 12 85 13 [2,6,0,11,1,9,0,5,0,4,3] [] [] t185736 = true := by
  dsimp only [t185736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201237_ok,t201238_ok,t201239_ok,t201240_ok]
  decide +kernel
def t185735 : CertTree := (.conflictDup 0 3 8 11)
theorem t185735_ok : checkTreeNode 12 85 13 [2,6,11,0,1,9,0,5,12,4,3] [] [] t185735 = true := by
  decide +kernel
def t185734 : CertTree := (.conflictDup 1 3 6 8)
theorem t185734_ok : checkTreeNode 12 85 13 [2,6,11,0,1,9,12,5,0,4,3] [] [] t185734 = true := by
  decide +kernel
def t185733 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185733_ok : checkTreeNode 12 85 13 [2,6,11,12,1,9,0,5,0,4,3] [] [] t185733 = true := by
  decide +kernel
def t185732 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185732_ok : checkTreeNode 12 85 13 [2,6,11,0,1,9,0,5,0,4,3] [12] [] t185732 = true := by
  decide +kernel
def t185731 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t185731_ok : checkTreeNode 12 85 13 [2,6,0,9,1,0,12,5,11,4,3] [] [] t185731 = true := by
  decide +kernel
def t185730 : CertTree := (.advance 4 6 t201236)
theorem t185730_ok : checkTreeNode 12 85 13 [2,6,0,9,1,12,0,5,11,4,3] [] [] t185730 = true := by
  dsimp only [t185730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201236_ok]
  decide +kernel
def t185729 : CertTree := (.conflictDup 1 3 8 11)
theorem t185729_ok : checkTreeNode 12 85 13 [2,6,12,9,1,0,0,5,11,4,3] [] [] t185729 = true := by
  decide +kernel
def t185728 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t185728_ok : checkTreeNode 12 85 13 [2,6,0,9,1,0,0,5,11,4,3] [12] [] t185728 = true := by
  decide +kernel
def t185727 : CertTree := (.branch false t201232 [(2,t201233),(6,t201234),(8,t201235)])
theorem t185727_ok : checkTreeNode 12 85 13 [2,6,0,9,1,11,0,5,0,4,3] [] [] t185727 = true := by
  dsimp only [t185727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201232_ok,t201233_ok,t201234_ok,t201235_ok]
  decide +kernel
def t185726 : CertTree := (.conflictDup 0 3 7 9)
theorem t185726_ok : checkTreeNode 12 85 13 [2,6,9,0,1,10,0,5,12,4,3] [] [] t185726 = true := by
  decide +kernel
def t185725 : CertTree := (.conflictDup 0 3 6 8)
theorem t185725_ok : checkTreeNode 12 85 13 [2,6,9,0,1,10,12,5,0,4,3] [] [] t185725 = true := by
  decide +kernel
def t185724 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185724_ok : checkTreeNode 12 85 13 [2,6,9,12,1,10,0,5,0,4,3] [] [] t185724 = true := by
  decide +kernel
def t185723 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185723_ok : checkTreeNode 12 85 13 [2,6,9,0,1,10,0,5,0,4,3] [12] [] t185723 = true := by
  decide +kernel
def t157009 : CertTree := (.branch false t185846 [(2,t185847),(3,t185848),(6,t185849)])
theorem t157009_ok : checkTreeNode 12 85 12 [3,4,0,0,1,5,0,9,11,8,2] [] [] t157009 = true := by
  dsimp only [t157009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185846_ok,t185847_ok,t185848_ok,t185849_ok]
  decide +kernel
def t157008 : CertTree := (.dual 9997 [(294,p 0x5cb4a05a4e29261492913c618830c2),(294,p 0x5cb4a0524e252612928f34618830c2),(588,p 0xb92940d1c318818c2),(883,p 0x94a418c6)] [])
theorem t157008_ok : checkTreeNode 12 85 12 [3,4,0,0,1,5,11,9,0,8,2] [] [] t157008 = true := by
  decide +kernel
def t157007 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839439c834518828c2),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t157007_ok : checkTreeNode 12 85 12 [3,4,0,11,1,5,0,9,0,8,2] [] [] t157007 = true := by
  decide +kernel
def t157006 : CertTree := (.branch false t185842 [(3,t185843),(6,t185844),(8,t185845)])
theorem t157006_ok : checkTreeNode 12 85 12 [3,4,11,0,1,5,0,9,0,8,2] [] [] t157006 = true := by
  dsimp only [t157006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185842_ok,t185843_ok,t185844_ok,t185845_ok]
  decide +kernel
def t157005 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157005_ok : checkTreeNode 12 85 12 [3,4,0,0,1,5,0,9,0,8,2] [11] [] t157005 = true := by
  decide +kernel
def t157004 : CertTree := (.advance 0 3 t185841)
theorem t157004_ok : checkTreeNode 12 85 12 [3,4,5,0,1,0,8,10,6,11,2] [] [] t157004 = true := by
  dsimp only [t157004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185841_ok]
  decide +kernel
def t157003 : CertTree := (.conflictDup 0 3 4 6)
theorem t157003_ok : checkTreeNode 12 85 12 [3,4,5,0,1,11,8,10,6,0,2] [] [] t157003 = true := by
  decide +kernel
def t157002 : CertTree := (.conflictDup 2 4 7 9)
theorem t157002_ok : checkTreeNode 12 85 12 [3,4,5,11,1,0,8,10,6,0,2] [] [] t157002 = true := by
  decide +kernel
def t157001 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t157001_ok : checkTreeNode 12 85 12 [3,4,5,0,1,0,8,10,6,0,2] [11] [] t157001 = true := by
  decide +kernel
def t157000 : CertTree := (.dual 4 [(1,p 0x990838f1cc5162906),(1,p 0x4210)] [])
theorem t157000_ok : checkTreeNode 12 85 12 [3,4,5,0,1,0,6,0,11,8,2] [] [] t157000 = true := by
  decide +kernel
def t156999 : CertTree := (.dual 9 [(1,p 0x5cb4a04a4e44831468a41852082902),(1,p 0x25291a318a),(1,p 0x4a52)] [])
theorem t156999_ok : checkTreeNode 12 85 12 [3,4,5,0,1,0,6,11,0,8,2] [] [] t156999 = true := by
  decide +kernel
def t156998 : CertTree := (.conflictDup 0 3 4 6)
theorem t156998_ok : checkTreeNode 12 85 12 [3,4,5,0,1,11,6,0,0,8,2] [] [] t156998 = true := by
  decide +kernel
def t156997 : CertTree := (.conflictDup 0 3 3 5)
theorem t156997_ok : checkTreeNode 12 85 12 [3,4,5,11,1,0,6,0,0,8,2] [] [] t156997 = true := by
  decide +kernel
def t156996 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t156996_ok : checkTreeNode 12 85 12 [3,4,5,0,1,0,6,0,0,8,2] [11] [] t156996 = true := by
  decide +kernel
def t156995 : CertTree := (.advance 0 3 t185840)
theorem t156995_ok : checkTreeNode 12 85 12 [3,4,5,0,1,0,6,10,8,11,2] [] [] t156995 = true := by
  dsimp only [t156995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185840_ok]
  decide +kernel
def t156994 : CertTree := (.conflictDup 4 7 7 9)
theorem t156994_ok : checkTreeNode 12 85 12 [3,4,5,0,1,11,6,10,8,0,2] [] [] t156994 = true := by
  decide +kernel
def t156993 : CertTree := (.conflictDup 0 5 6 9)
theorem t156993_ok : checkTreeNode 12 85 12 [3,4,5,11,1,0,6,10,8,0,2] [] [] t156993 = true := by
  decide +kernel
def t156992 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t156992_ok : checkTreeNode 12 85 12 [3,4,5,0,1,0,6,10,8,0,2] [11] [] t156992 = true := by
  decide +kernel
def t156914 : CertTree := (.branch false t185746 [(2,t185747),(3,t185748),(8,t185749)])
theorem t156914_ok : checkTreeNode 12 85 12 [2,6,0,0,1,10,9,5,0,4,3] [] [] t156914 = true := by
  dsimp only [t156914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185746_ok,t185747_ok,t185748_ok,t185749_ok]
  decide +kernel
def t156913 : CertTree := (.conflictDup 0 3 8 11)
theorem t156913_ok : checkTreeNode 12 85 12 [2,6,10,0,1,0,9,5,11,4,3] [] [] t156913 = true := by
  decide +kernel
def t156912 : CertTree := (.advance 4 6 t185745)
theorem t156912_ok : checkTreeNode 12 85 12 [2,6,10,0,1,11,9,5,0,4,3] [] [] t156912 = true := by
  dsimp only [t156912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185745_ok]
  decide +kernel
def t156911 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t156911_ok : checkTreeNode 12 85 12 [2,6,10,11,1,0,9,5,0,4,3] [] [] t156911 = true := by
  decide +kernel
def t156910 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156910_ok : checkTreeNode 12 85 12 [2,6,10,0,1,0,9,5,0,4,3] [11] [] t156910 = true := by
  decide +kernel
def t156909 : CertTree := (.branch false t185741 [(2,t185742),(3,t185743),(6,t185744)])
theorem t156909_ok : checkTreeNode 12 85 12 [2,6,0,0,1,9,0,5,11,4,3] [] [] t156909 = true := by
  dsimp only [t156909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185741_ok,t185742_ok,t185743_ok,t185744_ok]
  decide +kernel
def t156908 : CertTree := (.branch false t185737 [(2,t185738),(3,t185739),(8,t185740)])
theorem t156908_ok : checkTreeNode 12 85 12 [2,6,0,0,1,9,11,5,0,4,3] [] [] t156908 = true := by
  dsimp only [t156908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185737_ok,t185738_ok,t185739_ok,t185740_ok]
  decide +kernel
def t156907 : CertTree := (.advance 3 5 t185736)
theorem t156907_ok : checkTreeNode 12 85 12 [2,6,0,11,1,9,0,5,0,4,3] [] [] t156907 = true := by
  dsimp only [t156907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185736_ok]
  decide +kernel
def t156906 : CertTree := (.branch false t185732 [(3,t185733),(6,t185734),(8,t185735)])
theorem t156906_ok : checkTreeNode 12 85 12 [2,6,11,0,1,9,0,5,0,4,3] [] [] t156906 = true := by
  dsimp only [t156906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185732_ok,t185733_ok,t185734_ok,t185735_ok]
  decide +kernel
def t156905 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156905_ok : checkTreeNode 12 85 12 [2,6,0,0,1,9,0,5,0,4,3] [11] [] t156905 = true := by
  decide +kernel
def t156904 : CertTree := (.branch false t185728 [(2,t185729),(5,t185730),(6,t185731)])
theorem t156904_ok : checkTreeNode 12 85 12 [2,6,0,9,1,0,0,5,11,4,3] [] [] t156904 = true := by
  dsimp only [t156904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185728_ok,t185729_ok,t185730_ok,t185731_ok]
  decide +kernel
def t156903 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t156903_ok : checkTreeNode 12 85 12 [2,6,0,9,1,0,11,5,0,4,3] [] [] t156903 = true := by
  decide +kernel
def t156902 : CertTree := (.advance 4 6 t185727)
theorem t156902_ok : checkTreeNode 12 85 12 [2,6,0,9,1,11,0,5,0,4,3] [] [] t156902 = true := by
  dsimp only [t156902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185727_ok]
  decide +kernel
def t156901 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t156901_ok : checkTreeNode 12 85 12 [2,6,11,9,1,0,0,5,0,4,3] [] [] t156901 = true := by
  decide +kernel
def t156900 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t156900_ok : checkTreeNode 12 85 12 [2,6,0,9,1,0,0,5,0,4,3] [11] [] t156900 = true := by
  decide +kernel
def t156899 : CertTree := (.branch false t185723 [(3,t185724),(6,t185725),(8,t185726)])
theorem t156899_ok : checkTreeNode 12 85 12 [2,6,9,0,1,10,0,5,0,4,3] [] [] t156899 = true := by
  dsimp only [t156899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185723_ok,t185724_ok,t185725_ok,t185726_ok]
  decide +kernel
def t117039 : CertTree := (.branch false t157005 [(2,t157006),(3,t157007),(6,t157008),(8,t157009)])
theorem t117039_ok : checkTreeNode 12 85 11 [3,4,0,0,1,5,0,9,0,8,2] [] [] t117039 = true := by
  dsimp only [t117039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157005_ok,t157006_ok,t157007_ok,t157008_ok,t157009_ok]
  decide +kernel
def t117038 : CertTree := (.conflictDup 0 3 9 11)
theorem t117038_ok : checkTreeNode 12 85 11 [3,4,5,0,1,0,8,0,6,10,2] [] [] t117038 = true := by
  decide +kernel
def t117037 : CertTree := (.branch false t157001 [(3,t157002),(5,t157003),(9,t157004)])
theorem t117037_ok : checkTreeNode 12 85 11 [3,4,5,0,1,0,8,10,6,0,2] [] [] t117037 = true := by
  dsimp only [t117037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157001_ok,t157002_ok,t157003_ok,t157004_ok]
  decide +kernel
def t117036 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0712830941478e41872083102),(2000,p 0xb5284210),(333,p 0x5a94)] [])
theorem t117036_ok : checkTreeNode 12 85 11 [3,4,5,0,1,10,8,0,6,0,2] [] [] t117036 = true := by
  decide +kernel
def t117035 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t117035_ok : checkTreeNode 12 85 11 [3,4,5,10,1,0,8,0,6,0,2] [] [] t117035 = true := by
  decide +kernel
def t117034 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t117034_ok : checkTreeNode 12 85 11 [3,4,5,0,1,0,8,0,6,0,2] [10] [] t117034 = true := by
  decide +kernel
def t117033 : CertTree := (.branch false t156996 [(3,t156997),(5,t156998),(7,t156999),(8,t157000)])
theorem t117033_ok : checkTreeNode 12 85 11 [3,4,5,0,1,0,6,0,0,8,2] [] [] t117033 = true := by
  dsimp only [t117033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156996_ok,t156997_ok,t156998_ok,t156999_ok,t157000_ok]
  decide +kernel
def t117032 : CertTree := (.conflictDup 0 3 9 11)
theorem t117032_ok : checkTreeNode 12 85 11 [3,4,5,0,1,0,6,0,8,10,2] [] [] t117032 = true := by
  decide +kernel
def t117031 : CertTree := (.branch false t156992 [(3,t156993),(5,t156994),(9,t156995)])
theorem t117031_ok : checkTreeNode 12 85 11 [3,4,5,0,1,0,6,10,8,0,2] [] [] t117031 = true := by
  dsimp only [t117031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156992_ok,t156993_ok,t156994_ok,t156995_ok]
  decide +kernel
def t117030 : CertTree := (.dual 10006 [(455,p 0xb96a4972d0712830941478e41872083102),(3181,p 0x16a5084202108)] [])
theorem t117030_ok : checkTreeNode 12 85 11 [3,4,5,0,1,10,6,0,8,0,2] [] [] t117030 = true := by
  decide +kernel
def t117029 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t117029_ok : checkTreeNode 12 85 11 [3,4,5,10,1,0,6,0,8,0,2] [] [] t117029 = true := by
  decide +kernel
def t117028 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t117028_ok : checkTreeNode 12 85 11 [3,4,5,0,1,0,6,0,8,0,2] [10] [] t117028 = true := by
  decide +kernel
def t116946 : CertTree := (.conflictDup 0 3 8 11)
theorem t116946_ok : checkTreeNode 12 85 11 [2,9,6,0,1,0,8,5,10,4,3] [] [] t116946 = true := by
  decide +kernel
def t116945 : CertTree := (.conflictDup 0 2 4 6)
theorem t116945_ok : checkTreeNode 12 85 11 [2,9,6,0,1,10,8,5,0,4,3] [] [] t116945 = true := by
  decide +kernel
def t116944 : CertTree := (.conflictDup 0 2 3 5)
theorem t116944_ok : checkTreeNode 12 85 11 [2,9,6,10,1,0,8,5,0,4,3] [] [] t116944 = true := by
  decide +kernel
def t116943 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t116943_ok : checkTreeNode 12 85 11 [2,9,6,0,1,0,8,5,0,4,3] [10] [] t116943 = true := by
  decide +kernel
def t116942 : CertTree := (.conflictDup 6 8 8 10)
theorem t116942_ok : checkTreeNode 12 85 11 [2,6,0,0,1,0,9,5,10,4,3] [] [] t116942 = true := by
  decide +kernel
def t116941 : CertTree := (.advance 4 6 t156914)
theorem t116941_ok : checkTreeNode 12 85 11 [2,6,0,0,1,10,9,5,0,4,3] [] [] t116941 = true := by
  dsimp only [t116941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156914_ok]
  decide +kernel
def t116940 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t116940_ok : checkTreeNode 12 85 11 [2,6,0,10,1,0,9,5,0,4,3] [] [] t116940 = true := by
  decide +kernel
def t116939 : CertTree := (.branch false t156910 [(3,t156911),(5,t156912),(8,t156913)])
theorem t116939_ok : checkTreeNode 12 85 11 [2,6,10,0,1,0,9,5,0,4,3] [] [] t116939 = true := by
  dsimp only [t116939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156910_ok,t156911_ok,t156912_ok,t156913_ok]
  decide +kernel
def t116938 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t116938_ok : checkTreeNode 12 85 11 [2,6,0,0,1,0,9,5,0,4,3] [10] [] t116938 = true := by
  decide +kernel
def t116937 : CertTree := (.branch false t156905 [(2,t156906),(3,t156907),(6,t156908),(8,t156909)])
theorem t116937_ok : checkTreeNode 12 85 11 [2,6,0,0,1,9,0,5,0,4,3] [] [] t116937 = true := by
  dsimp only [t116937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156905_ok,t156906_ok,t156907_ok,t156908_ok,t156909_ok]
  decide +kernel
def t116936 : CertTree := (.branch false t156900 [(2,t156901),(5,t156902),(6,t156903),(8,t156904)])
theorem t116936_ok : checkTreeNode 12 85 11 [2,6,0,9,1,0,0,5,0,4,3] [] [] t116936 = true := by
  dsimp only [t116936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156900_ok,t156901_ok,t156902_ok,t156903_ok,t156904_ok]
  decide +kernel
def t116935 : CertTree := (.conflictDup 0 3 8 11)
theorem t116935_ok : checkTreeNode 12 85 11 [2,6,9,0,1,0,0,5,10,4,3] [] [] t116935 = true := by
  decide +kernel
def t116934 : CertTree := (.conflictDup 1 3 6 8)
theorem t116934_ok : checkTreeNode 12 85 11 [2,6,9,0,1,0,10,5,0,4,3] [] [] t116934 = true := by
  decide +kernel
def t116933 : CertTree := (.advance 4 6 t156899)
theorem t116933_ok : checkTreeNode 12 85 11 [2,6,9,0,1,10,0,5,0,4,3] [] [] t116933 = true := by
  dsimp only [t116933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156899_ok]
  decide +kernel
def t116932 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t116932_ok : checkTreeNode 12 85 11 [2,6,9,10,1,0,0,5,0,4,3] [] [] t116932 = true := by
  decide +kernel
def t116931 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t116931_ok : checkTreeNode 12 85 11 [2,6,9,0,1,0,0,5,0,4,3] [10] [] t116931 = true := by
  decide +kernel
def t78061 : CertTree := (.dual 3 [(1,p 0x4cf1ce60e728d1c318818c2)] [])
theorem t78061_ok : checkTreeNode 12 85 10 [3,4,0,0,1,5,0,0,9,8,2] [] [] t78061 = true := by
  decide +kernel
def t78060 : CertTree := (.advance 9 11 t117039)
theorem t78060_ok : checkTreeNode 12 85 10 [3,4,0,0,1,5,0,9,0,8,2] [] [] t78060 = true := by
  dsimp only [t78060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117039_ok]
  decide +kernel
def t78059 : CertTree := (.dual 9994 [(169,p 0xbae5a0e2d061682913c718830c2),(170,p 0xbae5a0e29061482913c718830c2),(169,p 0xbae5a0e29061482913c618830c2),(1017,p 0x2e890838b1c318818c2)] [])
theorem t78059_ok : checkTreeNode 12 85 10 [3,4,0,0,1,5,9,0,0,8,2] [] [] t78059 = true := by
  decide +kernel
def t78058 : CertTree := (.conflictDup 3 5 9 11)
theorem t78058_ok : checkTreeNode 12 85 10 [3,4,0,9,1,5,0,0,0,8,2] [] [] t78058 = true := by
  decide +kernel
def t78057 : CertTree := (.dual 9998 [(769,p 0xbaea92730939478c41862083102),(1539,p 0x9a239ce)] [])
theorem t78057_ok : checkTreeNode 12 85 10 [3,4,9,0,1,5,0,0,0,8,2] [] [] t78057 = true := by
  decide +kernel
def t78056 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t78056_ok : checkTreeNode 12 85 10 [3,4,0,0,1,5,0,0,0,8,2] [9] [] t78056 = true := by
  decide +kernel
def t78055 : CertTree := (.branch false t117034 [(3,t117035),(5,t117036),(7,t117037),(9,t117038)])
theorem t78055_ok : checkTreeNode 12 85 10 [3,4,5,0,1,0,8,0,6,0,2] [] [] t78055 = true := by
  dsimp only [t78055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117034_ok,t117035_ok,t117036_ok,t117037_ok,t117038_ok]
  decide +kernel
def t78054 : CertTree := (.advance 9 11 t117033)
theorem t78054_ok : checkTreeNode 12 85 10 [3,4,5,0,1,0,6,0,0,8,2] [] [] t78054 = true := by
  dsimp only [t78054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117033_ok]
  decide +kernel
def t78053 : CertTree := (.branch false t117028 [(3,t117029),(5,t117030),(7,t117031),(9,t117032)])
theorem t78053_ok : checkTreeNode 12 85 10 [3,4,5,0,1,0,6,0,8,0,2] [] [] t78053 = true := by
  dsimp only [t78053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117028_ok,t117029_ok,t117030_ok,t117031_ok,t117032_ok]
  decide +kernel
def t77906 : CertTree := (.conflictDup 6 8 8 10)
theorem t77906_ok : checkTreeNode 12 85 10 [2,0,6,0,1,0,8,5,9,4,3] [] [] t77906 = true := by
  decide +kernel
def t77905 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb94940b14830e1882),(3,p 0x1884)] [])
theorem t77905_ok : checkTreeNode 12 85 10 [2,0,6,0,1,9,8,5,0,4,3] [] [] t77905 = true := by
  decide +kernel
def t77904 : CertTree := (.dual 10002 [(531,p 0x5cb4a05a4e4c8314398818c3162882),(439,p 0x5cb4a04a4e447314398818c3162882),(151,p 0x1729281a318a18c40a1082),(19,p 0x1725281a318a18c40a1082),(15,p 0x1525281a318a18c40a1082),(19,p 0x29291a318a18c40a1082),(351,p 0x525218c60a1082),(215,p 0x18c60a1082),(351,p 0xa1082)] [])
theorem t77904_ok : checkTreeNode 12 85 10 [2,0,6,9,1,0,8,5,0,4,3] [] [] t77904 = true := by
  decide +kernel
def t77903 : CertTree := (.branch false t116943 [(3,t116944),(5,t116945),(8,t116946)])
theorem t77903_ok : checkTreeNode 12 85 10 [2,9,6,0,1,0,8,5,0,4,3] [] [] t77903 = true := by
  dsimp only [t77903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116943_ok,t116944_ok,t116945_ok,t116946_ok]
  decide +kernel
def t77902 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t77902_ok : checkTreeNode 12 85 10 [2,0,6,0,1,0,8,5,0,4,3] [9] [] t77902 = true := by
  decide +kernel
def t77901 : CertTree := (.conflictDup 0 3 8 11)
theorem t77901_ok : checkTreeNode 12 85 10 [2,8,6,0,1,0,0,5,9,4,3] [] [] t77901 = true := by
  decide +kernel
def t77900 : CertTree := (.conflictDup 1 3 6 8)
theorem t77900_ok : checkTreeNode 12 85 10 [2,8,6,0,1,0,9,5,0,4,3] [] [] t77900 = true := by
  decide +kernel
def t77899 : CertTree := (.conflictDup 0 2 4 6)
theorem t77899_ok : checkTreeNode 12 85 10 [2,8,6,0,1,9,0,5,0,4,3] [] [] t77899 = true := by
  decide +kernel
def t77898 : CertTree := (.conflictDup 0 2 3 5)
theorem t77898_ok : checkTreeNode 12 85 10 [2,8,6,9,1,0,0,5,0,4,3] [] [] t77898 = true := by
  decide +kernel
def t77897 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t77897_ok : checkTreeNode 12 85 10 [2,8,6,0,1,0,0,5,0,4,3] [9] [] t77897 = true := by
  decide +kernel
def t77896 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t77896_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,0,5,9,4,3] [] [] t77896 = true := by
  decide +kernel
def t77895 : CertTree := (.branch false t116938 [(2,t116939),(3,t116940),(5,t116941),(8,t116942)])
theorem t77895_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,9,5,0,4,3] [] [] t77895 = true := by
  dsimp only [t77895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116938_ok,t116939_ok,t116940_ok,t116941_ok,t116942_ok]
  decide +kernel
def t77894 : CertTree := (.advance 4 6 t116937)
theorem t77894_ok : checkTreeNode 12 85 10 [2,6,0,0,1,9,0,5,0,4,3] [] [] t77894 = true := by
  dsimp only [t77894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116937_ok]
  decide +kernel
def t77893 : CertTree := (.advance 3 5 t116936)
theorem t77893_ok : checkTreeNode 12 85 10 [2,6,0,9,1,0,0,5,0,4,3] [] [] t77893 = true := by
  dsimp only [t77893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116936_ok]
  decide +kernel
def t77892 : CertTree := (.branch false t116931 [(3,t116932),(5,t116933),(6,t116934),(8,t116935)])
theorem t77892_ok : checkTreeNode 12 85 10 [2,6,9,0,1,0,0,5,0,4,3] [] [] t77892 = true := by
  dsimp only [t77892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116931_ok,t116932_ok,t116933_ok,t116934_ok,t116935_ok]
  decide +kernel
def t77891 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77891_ok : checkTreeNode 12 85 10 [2,6,0,0,1,0,0,5,0,4,3] [9] [] t77891 = true := by
  decide +kernel
def t42370 : CertTree := (.branch false t78056 [(2,t78057),(3,t78058),(6,t78059),(7,t78060),(8,t78061)])
theorem t42370_ok : checkTreeNode 12 85 9 [3,4,0,0,1,5,0,0,0,8,2] [] [] t42370 = true := by
  dsimp only [t42370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78056_ok,t78057_ok,t78058_ok,t78059_ok,t78060_ok,t78061_ok]
  decide +kernel
def t42369 : CertTree := (.dual 10001 [(488,p 0x2e5a925d524e612728f34618830c2),(975,p 0x2e5a924d11ce60e728d1c318818c2),(244,p 0x2e5a924cf1ce60e728d1c318818c2),(488,p 0x16a50842018c6),(732,p 0xa5284210)] [])
theorem t42369_ok : checkTreeNode 12 85 9 [3,4,0,0,1,5,0,0,8,0,2] [] [] t42369 = true := by
  decide +kernel
def t42368 : CertTree := (.dual 10003 [(175,p 0x2eb9694172ce61672913c618830c2),(527,p 0x2eb96941724e612729134618830c2),(1403,p 0x5c94a418c6),(176,p 0x2a4a52)] [])
theorem t42368_ok : checkTreeNode 12 85 9 [3,4,0,0,1,5,0,8,0,0,2] [] [] t42368 = true := by
  decide +kernel
def t42367 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e29061482913c618830c2),(294,p 0x2ebae520e250612828f34618830c2),(294,p 0xbae990838d1c318818c2),(294,p 0x2eb92840d1c318818c2),(883,p 0x174c842018c6),(882,p 0x5294)] [])
theorem t42367_ok : checkTreeNode 12 85 9 [3,4,0,0,1,5,8,0,0,0,2] [] [] t42367 = true := by
  decide +kernel
def t42366 : CertTree := (.dual 9998 [(294,p 0x2ebaeb94730a39441c83c618830c2),(294,p 0x2ebaea92730939439c834618830c2),(294,p 0x175d344739839ca1c318818c2),(294,p 0x175d33c739839ca1c318818c2),(883,p 0x174c842018c6),(882,p 0x5294)] [])
theorem t42366_ok : checkTreeNode 12 85 9 [3,4,0,8,1,5,0,0,0,0,2] [] [] t42366 = true := by
  decide +kernel
def t42365 : CertTree := (.dual 9999 [(769,p 0x2ebae992730939478c41862083102),(2308,p 0x2e9a239ce),(769,p 0x2a4a52)] [])
theorem t42365_ok : checkTreeNode 12 85 9 [3,4,8,0,1,5,0,0,0,0,2] [] [] t42365 = true := by
  decide +kernel
def t42364 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t42364_ok : checkTreeNode 12 85 9 [3,4,0,0,1,5,0,0,0,0,2] [8] [] t42364 = true := by
  decide +kernel
def t42363 : CertTree := (.dual 10000 [(10000,p 0x113c63182108)] [])
theorem t42363_ok : checkTreeNode 12 85 9 [3,4,5,0,1,0,0,0,6,8,2] [] [] t42363 = true := by
  decide +kernel
def t42362 : CertTree := (.dual 10000 [(263,p 0x172d4916a4174c931468c41852082902),(263,p 0x172d4916a4134c931468c41852082902),(263,p 0x172d4916a4134c931468a41852082902),(1185,p 0xb96a4913463142908)] [])
theorem t42362_ok : checkTreeNode 12 85 9 [3,4,5,0,1,0,0,8,6,0,2] [] [] t42362 = true := by
  decide +kernel
def t42361 : CertTree := (.advance 1 3 t78055)
theorem t42361_ok : checkTreeNode 12 85 9 [3,4,5,0,1,0,8,0,6,0,2] [] [] t42361 = true := by
  dsimp only [t42361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78055_ok]
  decide +kernel
def t42360 : CertTree := (.conflictDup 1 3 4 6)
theorem t42360_ok : checkTreeNode 12 85 9 [3,4,5,0,1,8,0,0,6,0,2] [] [] t42360 = true := by
  decide +kernel
def t42359 : CertTree := (.conflictDup 1 3 3 5)
theorem t42359_ok : checkTreeNode 12 85 9 [3,4,5,8,1,0,0,0,6,0,2] [] [] t42359 = true := by
  decide +kernel
def t42358 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t42358_ok : checkTreeNode 12 85 9 [3,4,5,0,1,0,0,0,6,0,2] [8] [] t42358 = true := by
  decide +kernel
def t42357 : CertTree := (.advance 1 3 t78054)
theorem t42357_ok : checkTreeNode 12 85 9 [3,4,5,0,1,0,6,0,0,8,2] [] [] t42357 = true := by
  dsimp only [t42357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78054_ok]
  decide +kernel
def t42356 : CertTree := (.advance 1 3 t78053)
theorem t42356_ok : checkTreeNode 12 85 9 [3,4,5,0,1,0,6,0,8,0,2] [] [] t42356 = true := by
  dsimp only [t42356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78053_ok]
  decide +kernel
def t42355 : CertTree := (.dual 10002 [(645,p 0x175cb4a05a4e4c831478c41852082902),(323,p 0x175cb4a05a4e44831468a41852082902),(645,p 0x1725291a318a),(968,p 0x5294)] [])
theorem t42355_ok : checkTreeNode 12 85 9 [3,4,5,0,1,0,6,8,0,0,2] [] [] t42355 = true := by
  decide +kernel
def t42354 : CertTree := (.conflictDup 1 3 4 6)
theorem t42354_ok : checkTreeNode 12 85 9 [3,4,5,0,1,8,6,0,0,0,2] [] [] t42354 = true := by
  decide +kernel
def t42353 : CertTree := (.conflictDup 1 3 3 5)
theorem t42353_ok : checkTreeNode 12 85 9 [3,4,5,8,1,0,6,0,0,0,2] [] [] t42353 = true := by
  decide +kernel
def t42352 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t42352_ok : checkTreeNode 12 85 9 [3,4,5,0,1,0,6,0,0,0,2] [8] [] t42352 = true := by
  decide +kernel
def t42260 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t42260_ok : checkTreeNode 12 85 9 [2,0,0,0,1,0,6,8,5,4,3] [] [] t42260 = true := by
  decide +kernel
def t42259 : CertTree := (.conflictDup 4 6 8 10)
theorem t42259_ok : checkTreeNode 12 85 9 [2,0,0,0,1,8,6,0,5,4,3] [] [] t42259 = true := by
  decide +kernel
def t42258 : CertTree := (.conflictDup 3 5 8 10)
theorem t42258_ok : checkTreeNode 12 85 9 [2,0,0,8,1,0,6,0,5,4,3] [] [] t42258 = true := by
  decide +kernel
def t42257 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42257_ok : checkTreeNode 12 85 9 [2,0,8,0,1,0,6,0,5,4,3] [] [] t42257 = true := by
  decide +kernel
def t42256 : CertTree := (.dual 8 [(1,p 0x5c941c78e628b2c318818c2),(2,p 0x10840d18c51618c6),(1,p 0x18c6)] [])
theorem t42256_ok : checkTreeNode 12 85 9 [2,8,0,0,1,0,6,0,5,4,3] [] [] t42256 = true := by
  decide +kernel
def t42255 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42255_ok : checkTreeNode 12 85 9 [2,0,0,0,1,0,6,0,5,4,3] [8] [] t42255 = true := by
  decide +kernel
def t42254 : CertTree := (.dual 10001 [(312,p 0x2e990628f1883162882),(313,p 0x2a890628d1883162882),(313,p 0x2278e628d14830e1882),(937,p 0x89e318a14840e1882)] [])
theorem t42254_ok : checkTreeNode 12 85 9 [2,0,6,0,1,0,0,5,8,4,3] [] [] t42254 = true := by
  decide +kernel
def t42253 : CertTree := (.branch false t77902 [(1,t77903),(3,t77904),(5,t77905),(8,t77906)])
theorem t42253_ok : checkTreeNode 12 85 9 [2,0,6,0,1,0,8,5,0,4,3] [] [] t42253 = true := by
  dsimp only [t42253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77902_ok,t77903_ok,t77904_ok,t77905_ok,t77906_ok]
  decide +kernel
def t42252 : CertTree := (.dual 25 [(1,p 0xb96941320e610728d1883162882),(3,p 0xb96941120e610728d14830e1882),(5,p 0x1084)] [])
theorem t42252_ok : checkTreeNode 12 85 9 [2,0,6,0,1,8,0,5,0,4,3] [] [] t42252 = true := by
  decide +kernel
def t42251 : CertTree := (.dual 10002 [(531,p 0xb9694174c8314398818c3162882),(439,p 0xb969413447314398818c3162882),(151,p 0x5ca4a079a318a18c40a1082),(19,p 0x5c94a079a318a18c40a1082),(15,p 0x5494a079a318a18c40a1082),(19,p 0xa4a479a318a18c40a1082),(351,p 0x14948f18c60a1082),(215,p 0xf18c60a1082),(317,p 0x1ce70a1082),(34,p 0xa1082)] [])
theorem t42251_ok : checkTreeNode 12 85 9 [2,0,6,8,1,0,0,5,0,4,3] [] [] t42251 = true := by
  decide +kernel
def t42250 : CertTree := (.branch false t77897 [(3,t77898),(5,t77899),(6,t77900),(8,t77901)])
theorem t42250_ok : checkTreeNode 12 85 9 [2,8,6,0,1,0,0,5,0,4,3] [] [] t42250 = true := by
  dsimp only [t42250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77897_ok,t77898_ok,t77899_ok,t77900_ok,t77901_ok]
  decide +kernel
def t42249 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t42249_ok : checkTreeNode 12 85 9 [2,0,6,0,1,0,0,5,0,4,3] [8] [] t42249 = true := by
  decide +kernel
def t42248 : CertTree := (.branch false t77891 [(2,t77892),(3,t77893),(5,t77894),(6,t77895),(8,t77896)])
theorem t42248_ok : checkTreeNode 12 85 9 [2,6,0,0,1,0,0,5,0,4,3] [] [] t42248 = true := by
  dsimp only [t42248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77891_ok,t77892_ok,t77893_ok,t77894_ok,t77895_ok,t77896_ok]
  decide +kernel
def t21147 : CertTree := (.branch false t42364 [(2,t42365),(3,t42366),(6,t42367),(7,t42368),(8,t42369),(9,t42370)])
theorem t21147_ok : checkTreeNode 12 85 8 [3,4,0,0,1,5,0,0,0,0,2] [] [] t21147 = true := by
  dsimp only [t21147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42364_ok,t42365_ok,t42366_ok,t42367_ok,t42368_ok,t42369_ok,t42370_ok]
  decide +kernel
def t21146 : CertTree := (.branch false t42358 [(3,t42359),(5,t42360),(6,t42361),(7,t42362),(9,t42363)])
theorem t21146_ok : checkTreeNode 12 85 8 [3,4,5,0,1,0,0,0,6,0,2] [] [] t21146 = true := by
  dsimp only [t21146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42358_ok,t42359_ok,t42360_ok,t42361_ok,t42362_ok,t42363_ok]
  decide +kernel
def t21145 : CertTree := (.branch false t42352 [(3,t42353),(5,t42354),(7,t42355),(8,t42356),(9,t42357)])
theorem t21145_ok : checkTreeNode 12 85 8 [3,4,5,0,1,0,6,0,0,0,2] [] [] t21145 = true := by
  dsimp only [t21145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42352_ok,t42353_ok,t42354_ok,t42355_ok,t42356_ok,t42357_ok]
  decide +kernel
def t21074 : CertTree := (.branch false t42255 [(1,t42256),(2,t42257),(3,t42258),(5,t42259),(7,t42260)])
theorem t21074_ok : checkTreeNode 12 85 8 [2,0,0,0,1,0,6,0,5,4,3] [] [] t21074 = true := by
  dsimp only [t21074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42255_ok,t42256_ok,t42257_ok,t42258_ok,t42259_ok,t42260_ok]
  decide +kernel
def t21073 : CertTree := (.branch false t42249 [(1,t42250),(3,t42251),(5,t42252),(6,t42253),(8,t42254)])
theorem t21073_ok : checkTreeNode 12 85 8 [2,0,6,0,1,0,0,5,0,4,3] [] [] t21073 = true := by
  dsimp only [t21073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42249_ok,t42250_ok,t42251_ok,t42252_ok,t42253_ok,t42254_ok]
  decide +kernel
def t21072 : CertTree := (.advance 0 2 t42248)
theorem t21072_ok : checkTreeNode 12 85 8 [2,6,0,0,1,0,0,5,0,4,3] [] [] t21072 = true := by
  dsimp only [t21072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42248_ok]
  decide +kernel
def t10046 : CertTree := (.advance 0 2 t21147)
theorem t10046_ok : checkTreeNode 12 85 7 [3,4,0,0,1,5,0,0,0,0,2] [] [] t10046 = true := by
  dsimp only [t10046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21147_ok]
  decide +kernel
def t10045 : CertTree := (.dual 20 [(2,p 0x175d344831468a41852082902),(2,p 0x1344f3463142108),(1,p 0x9a279a318a),(1,p 0x9a239ce),(2,p 0x94a439ce)] [])
theorem t10045_ok : checkTreeNode 12 85 7 [3,4,5,0,1,0,0,0,0,6,2] [] [] t10045 = true := by
  decide +kernel
def t10044 : CertTree := (.advance 0 2 t21146)
theorem t10044_ok : checkTreeNode 12 85 7 [3,4,5,0,1,0,0,0,6,0,2] [] [] t10044 = true := by
  dsimp only [t10044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21146_ok]
  decide +kernel
def t10043 : CertTree := (.dual 9 [(1,p 0x2eb96941544831468a41852082902),(1,p 0x5c94a479a318a)] [])
theorem t10043_ok : checkTreeNode 12 85 7 [3,4,5,0,1,0,0,6,0,0,2] [] [] t10043 = true := by
  decide +kernel
def t10042 : CertTree := (.advance 0 2 t21145)
theorem t10042_ok : checkTreeNode 12 85 7 [3,4,5,0,1,0,6,0,0,0,2] [] [] t10042 = true := by
  dsimp only [t10042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21145_ok]
  decide +kernel
def t10041 : CertTree := (.conflictDup 0 2 4 6)
theorem t10041_ok : checkTreeNode 12 85 7 [3,4,5,0,1,6,0,0,0,0,2] [] [] t10041 = true := by
  decide +kernel
def t10040 : CertTree := (.conflictDup 0 2 3 5)
theorem t10040_ok : checkTreeNode 12 85 7 [3,4,5,6,1,0,0,0,0,0,2] [] [] t10040 = true := by
  decide +kernel
def t10039 : CertTree := (.dual 48 [(2,p 0x5d75d74c831478c41852082902),(1,p 0x5d75d344731468a41842082102),(2,p 0x5d75d144731468841842082102),(3,p 0x5d74513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t10039_ok : checkTreeNode 12 85 7 [3,4,5,0,1,0,0,0,0,0,2] [6] [] t10039 = true := by
  decide +kernel
def t10018 : CertTree := (.dual 10001 [(234,p 0x5d71cc51e6922082),(351,p 0x54f1cc51a5922082),(351,p 0x4cf1cc51a58e1882),(204,p 0x4cf1cc51a48e1882),(410,p 0x3cf18c51648e1882),(146,p 0x3cf18c51648a1082),(29,p 0x3cf18c51638a1082),(1140,p 0xf18c61238a1082)] [])
theorem t10018_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,0,6,5,4,3] [] [] t10018 = true := by
  decide +kernel
def t10017 : CertTree := (.advance 9 11 t21074)
theorem t10017_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,6,0,5,4,3] [] [] t10017 = true := by
  dsimp only [t10017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21074_ok]
  decide +kernel
def t10016 : CertTree := (.conflictDup 4 6 9 11)
theorem t10016_ok : checkTreeNode 12 85 7 [2,0,0,0,1,6,0,0,5,4,3] [] [] t10016 = true := by
  decide +kernel
def t10015 : CertTree := (.conflictDup 3 5 9 11)
theorem t10015_ok : checkTreeNode 12 85 7 [2,0,0,6,1,0,0,0,5,4,3] [] [] t10015 = true := by
  decide +kernel
def t10014 : CertTree := (.dual 10001 [(71,p 0xba278e628d1883162882),(429,p 0xba278e628d14830e1882),(1214,p 0xba278e628b14830e1882),(286,p 0x9a278e628b14830e1882),(143,p 0x99e78e628b14830e1882),(286,p 0x2279e318a14840e1882)] [])
theorem t10014_ok : checkTreeNode 12 85 7 [2,0,6,0,1,0,0,0,5,4,3] [] [] t10014 = true := by
  decide +kernel
def t10013 : CertTree := (.dual 4 [(1,p 0x99e68c628b1c318818c2),(1,p 0x133cd18c51618c6),(2,p 0x39ce)] [])
theorem t10013_ok : checkTreeNode 12 85 7 [2,6,0,0,1,0,0,0,5,4,3] [] [] t10013 = true := by
  decide +kernel
def t10012 : CertTree := (.dual 48 [(2,p 0x175d320c51e6962882),(1,p 0x174d11cc51a5922082),(2,p 0x174511cc51a4922082),(3,p 0x1144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t10012_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,0,0,5,4,3] [6] [] t10012 = true := by
  decide +kernel
def t10011 : CertTree := (.dual 10001 [(234,p 0x5d71cc51e6922082),(351,p 0x54f1cc51a5922082),(351,p 0x4cf1cc51a58e1882),(204,p 0x4cf1cc51a48e1882),(410,p 0x3cf18c51648e1882),(146,p 0x3cf18c51648a1082),(29,p 0x3cf18c51638a1082),(1140,p 0xf18c61238a1082)] [])
theorem t10011_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,0,5,6,4,3] [] [] t10011 = true := by
  decide +kernel
def t10010 : CertTree := (.dual 10003 [(513,p 0x172d2816939324c5226962882),(256,p 0x172d2816939120c51e5962882),(257,p 0x172d2814939120c51a58e1882),(1282,p 0x38a1082),(256,p 0x1084)] [])
theorem t10010_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,6,5,0,4,3] [] [] t10010 = true := by
  decide +kernel
def t10009 : CertTree := (.conflictDup 4 6 9 11)
theorem t10009_ok : checkTreeNode 12 85 7 [2,0,0,0,1,6,0,5,0,4,3] [] [] t10009 = true := by
  decide +kernel
def t10008 : CertTree := (.conflictDup 3 5 9 11)
theorem t10008_ok : checkTreeNode 12 85 7 [2,0,0,6,1,0,0,5,0,4,3] [] [] t10008 = true := by
  decide +kernel
def t10007 : CertTree := (.advance 9 11 t21073)
theorem t10007_ok : checkTreeNode 12 85 7 [2,0,6,0,1,0,0,5,0,4,3] [] [] t10007 = true := by
  dsimp only [t10007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21073_ok]
  decide +kernel
def t10006 : CertTree := (.advance 9 11 t21072)
theorem t10006_ok : checkTreeNode 12 85 7 [2,6,0,0,1,0,0,5,0,4,3] [] [] t10006 = true := by
  dsimp only [t10006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21072_ok]
  decide +kernel
def t10005 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t10005_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,0,5,0,4,3] [6] [] t10005 = true := by
  decide +kernel
def t4057 : CertTree := (.advance 4 6 t10046)
theorem t4057_ok : checkTreeNode 12 85 6 [3,4,0,0,1,5,0,0,0,0,2] [] [] t4057 = true := by
  dsimp only [t4057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10046_ok]
  decide +kernel
def t4056 : CertTree := (.dual 10003 [(526,p 0x5d75d5448314398834518828c2),(527,p 0x5d75d344731439882c518828c2),(1579,p 0xba689e318c),(526,p 0x4a52)] [])
theorem t4056_ok : checkTreeNode 12 85 6 [3,4,0,5,1,0,0,0,0,0,2] [] [] t4056 = true := by
  decide +kernel
def t4055 : CertTree := (.branch false t10039 [(3,t10040),(5,t10041),(6,t10042),(7,t10043),(8,t10044),(9,t10045)])
theorem t4055_ok : checkTreeNode 12 85 6 [3,4,5,0,1,0,0,0,0,0,2] [] [] t4055 = true := by
  dsimp only [t4055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10039_ok,t10040_ok,t10041_ok,t10042_ok,t10043_ok,t10044_ok,t10045_ok]
  decide +kernel
def t4054 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t4054_ok : checkTreeNode 12 85 6 [3,4,0,0,1,0,0,0,0,0,2] [5] [] t4054 = true := by
  decide +kernel
def t4019 : CertTree := (.branch false t10012 [(1,t10013),(2,t10014),(3,t10015),(5,t10016),(6,t10017),(7,t10018)])
theorem t4019_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,0,5,4,3] [] [] t4019 = true := by
  dsimp only [t4019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10012_ok,t10013_ok,t10014_ok,t10015_ok,t10016_ok,t10017_ok,t10018_ok]
  decide +kernel
def t4018 : CertTree := (.branch false t10005 [(1,t10006),(2,t10007),(3,t10008),(5,t10009),(6,t10010),(8,t10011)])
theorem t4018_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,5,0,4,3] [] [] t4018 = true := by
  dsimp only [t4018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10005_ok,t10006_ok,t10007_ok,t10008_ok,t10009_ok,t10010_ok,t10011_ok]
  decide +kernel
end Pure12L85
