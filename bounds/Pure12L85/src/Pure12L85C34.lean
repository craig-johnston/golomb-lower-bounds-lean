import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201251 : CertTree := (.conflictDup 5 7 8 10)
theorem t201251_ok : checkTreeNode 12 85 14 [3,2,12,0,1,8,11,7,13,6,4] [] [] t201251 = true := by
  decide +kernel
def t201250 : CertTree := (.conflictDup 2 5 5 8)
theorem t201250_ok : checkTreeNode 12 85 14 [3,2,12,13,1,8,11,7,0,6,4] [] [] t201250 = true := by
  decide +kernel
def t201249 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201249_ok : checkTreeNode 12 85 14 [3,2,12,0,1,8,11,7,0,6,4] [13] [] t201249 = true := by
  decide +kernel
def t201248 : CertTree := (.conflictDup 4 7 8 10)
theorem t201248_ok : checkTreeNode 12 85 14 [3,2,12,0,1,7,11,9,13,6,4] [] [] t201248 = true := by
  decide +kernel
def t201247 : CertTree := (.conflictDup 1 4 5 8)
theorem t201247_ok : checkTreeNode 12 85 14 [3,2,12,13,1,7,11,9,0,6,4] [] [] t201247 = true := by
  decide +kernel
def t201246 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201246_ok : checkTreeNode 12 85 14 [3,2,12,0,1,7,11,9,0,6,4] [13] [] t201246 = true := by
  decide +kernel
def t185769 : CertTree := (.conflictDup 4 7 8 11)
theorem t185769_ok : checkTreeNode 12 85 13 [3,2,0,0,1,8,12,7,11,6,4] [] [] t185769 = true := by
  decide +kernel
def t185768 : CertTree := (.conflictDup 3 6 8 11)
theorem t185768_ok : checkTreeNode 12 85 13 [3,2,0,12,1,8,0,7,11,6,4] [] [] t185768 = true := by
  decide +kernel
def t185767 : CertTree := (.conflictDup 0 3 8 10)
theorem t185767_ok : checkTreeNode 12 85 13 [3,2,12,0,1,8,0,7,11,6,4] [] [] t185767 = true := by
  decide +kernel
def t185766 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185766_ok : checkTreeNode 12 85 13 [3,2,0,0,1,8,0,7,11,6,4] [12] [] t185766 = true := by
  decide +kernel
def t185765 : CertTree := (.conflictDup 6 8 8 10)
theorem t185765_ok : checkTreeNode 12 85 13 [3,2,0,0,1,8,11,7,12,6,4] [] [] t185765 = true := by
  decide +kernel
def t185764 : CertTree := (.dual 12 [(1,p 0xb96940b49c4a4c34618830c2)] [])
theorem t185764_ok : checkTreeNode 12 85 13 [3,2,0,12,1,8,11,7,0,6,4] [] [] t185764 = true := by
  decide +kernel
def t185763 : CertTree := (.branch false t201249 [(3,t201250),(8,t201251)])
theorem t185763_ok : checkTreeNode 12 85 13 [3,2,12,0,1,8,11,7,0,6,4] [] [] t185763 = true := by
  dsimp only [t185763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201249_ok,t201250_ok,t201251_ok]
  decide +kernel
def t185762 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185762_ok : checkTreeNode 12 85 13 [3,2,0,0,1,8,11,7,0,6,4] [12] [] t185762 = true := by
  decide +kernel
def t185761 : CertTree := (.conflictDup 6 8 8 11)
theorem t185761_ok : checkTreeNode 12 85 13 [3,2,0,0,1,7,12,9,11,6,4] [] [] t185761 = true := by
  decide +kernel
def t185760 : CertTree := (.conflictDup 3 6 7 9)
theorem t185760_ok : checkTreeNode 12 85 13 [3,2,0,12,1,7,0,9,11,6,4] [] [] t185760 = true := by
  decide +kernel
def t185759 : CertTree := (.conflictDup 0 3 8 10)
theorem t185759_ok : checkTreeNode 12 85 13 [3,2,12,0,1,7,0,9,11,6,4] [] [] t185759 = true := by
  decide +kernel
def t185758 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185758_ok : checkTreeNode 12 85 13 [3,2,0,0,1,7,0,9,11,6,4] [12] [] t185758 = true := by
  decide +kernel
def t185757 : CertTree := (.conflictDup 5 7 8 10)
theorem t185757_ok : checkTreeNode 12 85 13 [3,2,0,0,1,7,11,9,12,6,4] [] [] t185757 = true := by
  decide +kernel
def t185756 : CertTree := (.conflictDup 3 6 6 8)
theorem t185756_ok : checkTreeNode 12 85 13 [3,2,0,12,1,7,11,9,0,6,4] [] [] t185756 = true := by
  decide +kernel
def t185755 : CertTree := (.branch false t201246 [(3,t201247),(8,t201248)])
theorem t185755_ok : checkTreeNode 12 85 13 [3,2,12,0,1,7,11,9,0,6,4] [] [] t185755 = true := by
  dsimp only [t185755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201246_ok,t201247_ok,t201248_ok]
  decide +kernel
def t185754 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185754_ok : checkTreeNode 12 85 13 [3,2,0,0,1,7,11,9,0,6,4] [12] [] t185754 = true := by
  decide +kernel
def t185753 : CertTree := (.conflictDup 4 7 8 11)
theorem t185753_ok : checkTreeNode 12 85 13 [3,2,0,0,1,8,12,6,10,7,4] [] [] t185753 = true := by
  decide +kernel
def t185752 : CertTree := (.conflictDup 3 6 8 11)
theorem t185752_ok : checkTreeNode 12 85 13 [3,2,0,12,1,8,0,6,10,7,4] [] [] t185752 = true := by
  decide +kernel
def t185751 : CertTree := (.conflictDup 0 3 8 10)
theorem t185751_ok : checkTreeNode 12 85 13 [3,2,12,0,1,8,0,6,10,7,4] [] [] t185751 = true := by
  decide +kernel
def t185750 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185750_ok : checkTreeNode 12 85 13 [3,2,0,0,1,8,0,6,10,7,4] [12] [] t185750 = true := by
  decide +kernel
def t156925 : CertTree := (.branch false t185766 [(2,t185767),(3,t185768),(6,t185769)])
theorem t156925_ok : checkTreeNode 12 85 12 [3,2,0,0,1,8,0,7,11,6,4] [] [] t156925 = true := by
  dsimp only [t156925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185766_ok,t185767_ok,t185768_ok,t185769_ok]
  decide +kernel
def t156924 : CertTree := (.branch false t185762 [(2,t185763),(3,t185764),(8,t185765)])
theorem t156924_ok : checkTreeNode 12 85 12 [3,2,0,0,1,8,11,7,0,6,4] [] [] t156924 = true := by
  dsimp only [t156924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185762_ok,t185763_ok,t185764_ok,t185765_ok]
  decide +kernel
def t156923 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839439c834518828c2),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t156923_ok : checkTreeNode 12 85 12 [3,2,0,11,1,8,0,7,0,6,4] [] [] t156923 = true := by
  decide +kernel
def t156922 : CertTree := (.dual 9 [(1,p 0x5cb4a0990730839468a41852082902),(2,p 0x94a439ce)] [])
theorem t156922_ok : checkTreeNode 12 85 12 [3,2,11,0,1,8,0,7,0,6,4] [] [] t156922 = true := by
  decide +kernel
def t156921 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156921_ok : checkTreeNode 12 85 12 [3,2,0,0,1,8,0,7,0,6,4] [11] [] t156921 = true := by
  decide +kernel
def t156920 : CertTree := (.branch false t185758 [(2,t185759),(3,t185760),(6,t185761)])
theorem t156920_ok : checkTreeNode 12 85 12 [3,2,0,0,1,7,0,9,11,6,4] [] [] t156920 = true := by
  dsimp only [t156920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185758_ok,t185759_ok,t185760_ok,t185761_ok]
  decide +kernel
def t156919 : CertTree := (.branch false t185754 [(2,t185755),(3,t185756),(8,t185757)])
theorem t156919_ok : checkTreeNode 12 85 12 [3,2,0,0,1,7,11,9,0,6,4] [] [] t156919 = true := by
  dsimp only [t156919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185754_ok,t185755_ok,t185756_ok,t185757_ok]
  decide +kernel
def t156918 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839439c834518828c2),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t156918_ok : checkTreeNode 12 85 12 [3,2,0,11,1,7,0,9,0,6,4] [] [] t156918 = true := by
  decide +kernel
def t156917 : CertTree := (.dual 2 [(1,p 0x12948739c2908),(1,p 0x94a439ce)] [])
theorem t156917_ok : checkTreeNode 12 85 12 [3,2,11,0,1,7,0,9,0,6,4] [] [] t156917 = true := by
  decide +kernel
def t156916 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156916_ok : checkTreeNode 12 85 12 [3,2,0,0,1,7,0,9,0,6,4] [11] [] t156916 = true := by
  decide +kernel
def t156915 : CertTree := (.branch false t185750 [(2,t185751),(3,t185752),(6,t185753)])
theorem t156915_ok : checkTreeNode 12 85 12 [3,2,0,0,1,8,0,6,10,7,4] [] [] t156915 = true := by
  dsimp only [t156915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185750_ok,t185751_ok,t185752_ok,t185753_ok]
  decide +kernel
def t116953 : CertTree := (.branch false t156921 [(2,t156922),(3,t156923),(6,t156924),(8,t156925)])
theorem t116953_ok : checkTreeNode 12 85 11 [3,2,0,0,1,8,0,7,0,6,4] [] [] t116953 = true := by
  dsimp only [t116953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156921_ok,t156922_ok,t156923_ok,t156924_ok,t156925_ok]
  decide +kernel
def t116952 : CertTree := (.branch false t156916 [(2,t156917),(3,t156918),(6,t156919),(8,t156920)])
theorem t116952_ok : checkTreeNode 12 85 11 [3,2,0,0,1,7,0,9,0,6,4] [] [] t116952 = true := by
  dsimp only [t116952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156916_ok,t156917_ok,t156918_ok,t156919_ok,t156920_ok]
  decide +kernel
def t116951 : CertTree := (.advance 9 11 t156915)
theorem t116951_ok : checkTreeNode 12 85 11 [3,2,0,0,1,8,0,6,10,7,4] [] [] t116951 = true := by
  dsimp only [t116951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156915_ok]
  decide +kernel
def t116950 : CertTree := (.dual 10006 [(139,p 0x5cb4a05a4e2d2616929134618830c2),(417,p 0x5cb4a05a4e252612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t116950_ok : checkTreeNode 12 85 11 [3,2,0,0,1,8,10,6,0,7,4] [] [] t116950 = true := by
  decide +kernel
def t116949 : CertTree := (.conflictDup 3 5 9 11)
theorem t116949_ok : checkTreeNode 12 85 11 [3,2,0,10,1,8,0,6,0,7,4] [] [] t116949 = true := by
  decide +kernel
def t116948 : CertTree := (.dual 9 [(1,p 0x5cb4a0990730839468a41852082902),(2,p 0x94a439ce)] [])
theorem t116948_ok : checkTreeNode 12 85 11 [3,2,10,0,1,8,0,6,0,7,4] [] [] t116948 = true := by
  decide +kernel
def t116947 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116947_ok : checkTreeNode 12 85 11 [3,2,0,0,1,8,0,6,0,7,4] [10] [] t116947 = true := by
  decide +kernel
def t77944 : CertTree := (.conflictDup 6 8 8 11)
theorem t77944_ok : checkTreeNode 12 85 10 [3,2,0,0,1,0,8,9,7,6,4] [] [] t77944 = true := by
  decide +kernel
def t77943 : CertTree := (.conflictDup 4 6 9 11)
theorem t77943_ok : checkTreeNode 12 85 10 [3,2,0,0,1,9,8,0,7,6,4] [] [] t77943 = true := by
  decide +kernel
def t77942 : CertTree := (.conflictDup 3 5 9 11)
theorem t77942_ok : checkTreeNode 12 85 10 [3,2,0,9,1,0,8,0,7,6,4] [] [] t77942 = true := by
  decide +kernel
def t77941 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t77941_ok : checkTreeNode 12 85 10 [3,2,9,0,1,0,8,0,7,6,4] [] [] t77941 = true := by
  decide +kernel
def t77940 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77940_ok : checkTreeNode 12 85 10 [3,2,0,0,1,0,8,0,7,6,4] [9] [] t77940 = true := by
  decide +kernel
def t77939 : CertTree := (.dual 10000 [(625,p 0x890628f2c518828c2),(1250,p 0x78c628b1c318818c2),(208,p 0x68c628b1c318818c2),(417,p 0x3463142908)] [])
theorem t77939_ok : checkTreeNode 12 85 10 [3,2,0,0,1,0,9,7,8,6,4] [] [] t77939 = true := by
  decide +kernel
def t77938 : CertTree := (.conflictDup 4 6 9 11)
theorem t77938_ok : checkTreeNode 12 85 10 [3,2,0,0,1,9,0,7,8,6,4] [] [] t77938 = true := by
  decide +kernel
def t77937 : CertTree := (.conflictDup 3 5 9 11)
theorem t77937_ok : checkTreeNode 12 85 10 [3,2,0,9,1,0,0,7,8,6,4] [] [] t77937 = true := by
  decide +kernel
def t77936 : CertTree := (.conflictDup 0 3 8 10)
theorem t77936_ok : checkTreeNode 12 85 10 [3,2,9,0,1,0,0,7,8,6,4] [] [] t77936 = true := by
  decide +kernel
def t77935 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77935_ok : checkTreeNode 12 85 10 [3,2,0,0,1,0,0,7,8,6,4] [9] [] t77935 = true := by
  decide +kernel
def t77934 : CertTree := (.conflictDup 6 8 8 10)
theorem t77934_ok : checkTreeNode 12 85 10 [3,2,0,0,1,0,8,7,9,6,4] [] [] t77934 = true := by
  decide +kernel
def t77933 : CertTree := (.conflictDup 4 6 9 11)
theorem t77933_ok : checkTreeNode 12 85 10 [3,2,0,0,1,9,8,7,0,6,4] [] [] t77933 = true := by
  decide +kernel
def t77932 : CertTree := (.conflictDup 3 5 9 11)
theorem t77932_ok : checkTreeNode 12 85 10 [3,2,0,9,1,0,8,7,0,6,4] [] [] t77932 = true := by
  decide +kernel
def t77931 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e44831478a41852082902),(527,p 0x5cb4a0524e44831468a41852082902),(1052,p 0x25291a318a)] [])
theorem t77931_ok : checkTreeNode 12 85 10 [3,2,9,0,1,0,8,7,0,6,4] [] [] t77931 = true := by
  decide +kernel
def t77930 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t77930_ok : checkTreeNode 12 85 10 [3,2,0,0,1,0,8,7,0,6,4] [9] [] t77930 = true := by
  decide +kernel
def t77929 : CertTree := (.advance 9 11 t116953)
theorem t77929_ok : checkTreeNode 12 85 10 [3,2,0,0,1,8,0,7,0,6,4] [] [] t77929 = true := by
  dsimp only [t77929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116953_ok]
  decide +kernel
def t77928 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t77928_ok : checkTreeNode 12 85 10 [3,2,0,0,1,0,7,9,8,6,4] [] [] t77928 = true := by
  decide +kernel
def t77927 : CertTree := (.conflictDup 4 6 9 11)
theorem t77927_ok : checkTreeNode 12 85 10 [3,2,0,0,1,9,7,0,8,6,4] [] [] t77927 = true := by
  decide +kernel
def t77926 : CertTree := (.conflictDup 3 5 9 11)
theorem t77926_ok : checkTreeNode 12 85 10 [3,2,0,9,1,0,7,0,8,6,4] [] [] t77926 = true := by
  decide +kernel
def t77925 : CertTree := (.conflictDup 0 3 8 10)
theorem t77925_ok : checkTreeNode 12 85 10 [3,2,9,0,1,0,7,0,8,6,4] [] [] t77925 = true := by
  decide +kernel
def t77924 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77924_ok : checkTreeNode 12 85 10 [3,2,0,0,1,0,7,0,8,6,4] [9] [] t77924 = true := by
  decide +kernel
def t77923 : CertTree := (.conflictDup 6 8 8 10)
theorem t77923_ok : checkTreeNode 12 85 10 [3,2,0,0,1,0,7,8,9,6,4] [] [] t77923 = true := by
  decide +kernel
def t77922 : CertTree := (.conflictDup 4 6 9 11)
theorem t77922_ok : checkTreeNode 12 85 10 [3,2,0,0,1,9,7,8,0,6,4] [] [] t77922 = true := by
  decide +kernel
def t77921 : CertTree := (.conflictDup 3 5 9 11)
theorem t77921_ok : checkTreeNode 12 85 10 [3,2,0,9,1,0,7,8,0,6,4] [] [] t77921 = true := by
  decide +kernel
def t77920 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e44831478a41852082902),(527,p 0x5cb4a0524e44831468a41852082902),(1052,p 0x25291a318a)] [])
theorem t77920_ok : checkTreeNode 12 85 10 [3,2,9,0,1,0,7,8,0,6,4] [] [] t77920 = true := by
  decide +kernel
def t77919 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t77919_ok : checkTreeNode 12 85 10 [3,2,0,0,1,0,7,8,0,6,4] [9] [] t77919 = true := by
  decide +kernel
def t77918 : CertTree := (.dual 5 [(1,p 0x4d11ce60e728d1c318818c2),(1,p 0x44739c58e18c4)] [])
theorem t77918_ok : checkTreeNode 12 85 10 [3,2,0,0,1,7,0,0,9,6,4] [] [] t77918 = true := by
  decide +kernel
def t77917 : CertTree := (.advance 9 11 t116952)
theorem t77917_ok : checkTreeNode 12 85 10 [3,2,0,0,1,7,0,9,0,6,4] [] [] t77917 = true := by
  dsimp only [t77917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116952_ok]
  decide +kernel
def t77916 : CertTree := (.dual 9994 [(169,p 0xbae5a0e2d061682913c718830c2),(170,p 0xbae5a0e29061482913c718830c2),(169,p 0xbae5a0e29061482913c618830c2),(1017,p 0x2e890838b1c318818c2)] [])
theorem t77916_ok : checkTreeNode 12 85 10 [3,2,0,0,1,7,9,0,0,6,4] [] [] t77916 = true := by
  decide +kernel
def t77915 : CertTree := (.conflictDup 3 5 9 11)
theorem t77915_ok : checkTreeNode 12 85 10 [3,2,0,9,1,7,0,0,0,6,4] [] [] t77915 = true := by
  decide +kernel
def t77914 : CertTree := (.dual 10000 [(714,p 0xbae990730839468c41852082902),(715,p 0x2e9a239cc1ce5162906),(2142,p 0x9a239ce)] [])
theorem t77914_ok : checkTreeNode 12 85 10 [3,2,9,0,1,7,0,0,0,6,4] [] [] t77914 = true := by
  decide +kernel
def t77913 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t77913_ok : checkTreeNode 12 85 10 [3,2,0,0,1,7,0,0,0,6,4] [9] [] t77913 = true := by
  decide +kernel
def t77912 : CertTree := (.conflictDup 6 8 8 11)
theorem t77912_ok : checkTreeNode 12 85 10 [3,2,0,0,1,0,8,9,6,7,4] [] [] t77912 = true := by
  decide +kernel
def t77911 : CertTree := (.conflictDup 5 7 8 11)
theorem t77911_ok : checkTreeNode 12 85 10 [3,2,0,0,1,9,8,0,6,7,4] [] [] t77911 = true := by
  decide +kernel
def t77910 : CertTree := (.dual 10003 [(256,p 0x2e5a0e448314398834518828c2),(513,p 0x2e520e448314398834518828c2),(257,p 0x2e520e44831439882c518828c2),(512,p 0x21081a318a)] [])
theorem t77910_ok : checkTreeNode 12 85 10 [3,2,0,9,1,0,8,0,6,7,4] [] [] t77910 = true := by
  decide +kernel
def t77909 : CertTree := (.conflictDup 1 3 9 11)
theorem t77909_ok : checkTreeNode 12 85 10 [3,2,9,0,1,0,8,0,6,7,4] [] [] t77909 = true := by
  decide +kernel
def t77908 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77908_ok : checkTreeNode 12 85 10 [3,2,0,0,1,0,8,0,6,7,4] [9] [] t77908 = true := by
  decide +kernel
def t77907 : CertTree := (.branch false t116947 [(2,t116948),(3,t116949),(6,t116950),(8,t116951)])
theorem t77907_ok : checkTreeNode 12 85 10 [3,2,0,0,1,8,0,6,0,7,4] [] [] t77907 = true := by
  dsimp only [t77907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116947_ok,t116948_ok,t116949_ok,t116950_ok,t116951_ok]
  decide +kernel
def t42291 : CertTree := (.dual 20 [(1,p 0x2e992628f2c518828c2),(3,p 0x2268c628b1c318818c2),(2,p 0x3cd18c51618c6)] [])
theorem t42291_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,0,8,7,6,4] [] [] t42291 = true := by
  decide +kernel
def t42290 : CertTree := (.branch false t77940 [(2,t77941),(3,t77942),(5,t77943),(7,t77944)])
theorem t42290_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,8,0,7,6,4] [] [] t42290 = true := by
  dsimp only [t42290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77940_ok,t77941_ok,t77942_ok,t77943_ok,t77944_ok]
  decide +kernel
def t42289 : CertTree := (.dual 16 [(2,p 0x5511ce60e728d1c318818c2),(2,p 0x4cf1ce60e728d1c318818c2),(1,p 0x98e738b1c318818c2),(1,p 0x131ce71618c6)] [])
theorem t42289_ok : checkTreeNode 12 85 9 [3,2,0,0,1,8,0,0,7,6,4] [] [] t42289 = true := by
  decide +kernel
def t42288 : CertTree := (.dual 20 [(1,p 0x5d5448314398834618828c2),(1,p 0x5d33c731431882c518828c2),(5,p 0x89e318c)] [])
theorem t42288_ok : checkTreeNode 12 85 9 [3,2,0,8,1,0,0,0,7,6,4] [] [] t42288 = true := by
  decide +kernel
def t42287 : CertTree := (.conflictDup 1 3 9 11)
theorem t42287_ok : checkTreeNode 12 85 9 [3,2,8,0,1,0,0,0,7,6,4] [] [] t42287 = true := by
  decide +kernel
def t42286 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t42286_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,0,0,7,6,4] [8] [] t42286 = true := by
  decide +kernel
def t42285 : CertTree := (.branch false t77935 [(2,t77936),(3,t77937),(5,t77938),(6,t77939)])
theorem t42285_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,0,7,8,6,4] [] [] t42285 = true := by
  dsimp only [t42285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77935_ok,t77936_ok,t77937_ok,t77938_ok,t77939_ok]
  decide +kernel
def t42284 : CertTree := (.branch false t77930 [(2,t77931),(3,t77932),(5,t77933),(8,t77934)])
theorem t42284_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,8,7,0,6,4] [] [] t42284 = true := by
  dsimp only [t42284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77930_ok,t77931_ok,t77932_ok,t77933_ok,t77934_ok]
  decide +kernel
def t42283 : CertTree := (.advance 4 6 t77929)
theorem t42283_ok : checkTreeNode 12 85 9 [3,2,0,0,1,8,0,7,0,6,4] [] [] t42283 = true := by
  dsimp only [t42283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77929_ok]
  decide +kernel
def t42282 : CertTree := (.dual 10000 [(1111,p 0xb96941544831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t42282_ok : checkTreeNode 12 85 9 [3,2,0,8,1,0,0,7,0,6,4] [] [] t42282 = true := by
  decide +kernel
def t42281 : CertTree := (.conflictDup 1 3 9 11)
theorem t42281_ok : checkTreeNode 12 85 9 [3,2,8,0,1,0,0,7,0,6,4] [] [] t42281 = true := by
  decide +kernel
def t42280 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t42280_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,0,7,0,6,4] [8] [] t42280 = true := by
  decide +kernel
def t42279 : CertTree := (.branch false t77924 [(2,t77925),(3,t77926),(5,t77927),(7,t77928)])
theorem t42279_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,7,0,8,6,4] [] [] t42279 = true := by
  dsimp only [t42279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77924_ok,t77925_ok,t77926_ok,t77927_ok,t77928_ok]
  decide +kernel
def t42278 : CertTree := (.branch false t77919 [(2,t77920),(3,t77921),(5,t77922),(8,t77923)])
theorem t42278_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,7,8,0,6,4] [] [] t42278 = true := by
  dsimp only [t42278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77919_ok,t77920_ok,t77921_ok,t77922_ok,t77923_ok]
  decide +kernel
def t42277 : CertTree := (.dual 10008 [(455,p 0xbae5a0e2d061682933c718838c2),(909,p 0x2e890838b1c318818c2)] [])
theorem t42277_ok : checkTreeNode 12 85 9 [3,2,0,0,1,8,7,0,0,6,4] [] [] t42277 = true := by
  decide +kernel
def t42276 : CertTree := (.dual 10004 [(156,p 0xbae5a0e4c931441883c718830c2),(469,p 0xbae5a0e4c8314398834518828c2),(313,p 0xbae520e448314398834518828c2),(1093,p 0x4a52)] [])
theorem t42276_ok : checkTreeNode 12 85 9 [3,2,0,8,1,0,7,0,0,6,4] [] [] t42276 = true := by
  decide +kernel
def t42275 : CertTree := (.conflictDup 1 3 9 11)
theorem t42275_ok : checkTreeNode 12 85 9 [3,2,8,0,1,0,7,0,0,6,4] [] [] t42275 = true := by
  decide +kernel
def t42274 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t42274_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,7,0,0,6,4] [8] [] t42274 = true := by
  decide +kernel
def t42273 : CertTree := (.branch false t77913 [(2,t77914),(3,t77915),(6,t77916),(7,t77917),(8,t77918)])
theorem t42273_ok : checkTreeNode 12 85 9 [3,2,0,0,1,7,0,0,0,6,4] [] [] t42273 = true := by
  dsimp only [t42273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77913_ok,t77914_ok,t77915_ok,t77916_ok,t77917_ok,t77918_ok]
  decide +kernel
def t42272 : CertTree := (.dual 9999 [(714,p 0x2e992628f34618828c2),(715,p 0x2268c628b1c318818c2)] [])
theorem t42272_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,0,8,6,7,4] [] [] t42272 = true := by
  decide +kernel
def t42271 : CertTree := (.branch false t77908 [(2,t77909),(3,t77910),(5,t77911),(7,t77912)])
theorem t42271_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,8,0,6,7,4] [] [] t42271 = true := by
  dsimp only [t42271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77908_ok,t77909_ok,t77910_ok,t77911_ok,t77912_ok]
  decide +kernel
def t42270 : CertTree := (.dual 16 [(2,p 0x5511ce60e728d1c318818c2),(2,p 0x4cf1ce60e728d1c318818c2),(1,p 0x98e738b1c318818c2),(1,p 0x131ce71618c6)] [])
theorem t42270_ok : checkTreeNode 12 85 9 [3,2,0,0,1,8,0,0,6,7,4] [] [] t42270 = true := by
  decide +kernel
def t42269 : CertTree := (.dual 20 [(1,p 0x5d5448314398834618828c2),(1,p 0x5d33c731431882c518828c2),(5,p 0x89e318c)] [])
theorem t42269_ok : checkTreeNode 12 85 9 [3,2,0,8,1,0,0,0,6,7,4] [] [] t42269 = true := by
  decide +kernel
def t42268 : CertTree := (.conflictDup 0 3 8 10)
theorem t42268_ok : checkTreeNode 12 85 9 [3,2,8,0,1,0,0,0,6,7,4] [] [] t42268 = true := by
  decide +kernel
def t42267 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t42267_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,0,0,6,7,4] [8] [] t42267 = true := by
  decide +kernel
def t42266 : CertTree := (.dual 9999 [(714,p 0x2e992628f34618828c2),(715,p 0x2268c628b1c318818c2)] [])
theorem t42266_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,0,6,8,7,4] [] [] t42266 = true := by
  decide +kernel
def t42265 : CertTree := (.dual 10002 [(385,p 0xb96940b49c992628f34618828c2),(512,p 0xb96940a49c890628d2c518828c2),(129,p 0xb96940949c890628b1c318818c2),(256,p 0x5494a078e628b1c318818c2)] [])
theorem t42265_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,8,6,0,7,4] [] [] t42265 = true := by
  decide +kernel
def t42264 : CertTree := (.advance 4 6 t77907)
theorem t42264_ok : checkTreeNode 12 85 9 [3,2,0,0,1,8,0,6,0,7,4] [] [] t42264 = true := by
  dsimp only [t42264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77907_ok]
  decide +kernel
def t42263 : CertTree := (.dual 10000 [(1111,p 0xb96941544831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t42263_ok : checkTreeNode 12 85 9 [3,2,0,8,1,0,0,6,0,7,4] [] [] t42263 = true := by
  decide +kernel
def t42262 : CertTree := (.dual 10 [(1,p 0xb96941544831468c41852082902),(2,p 0x25291e318c)] [])
theorem t42262_ok : checkTreeNode 12 85 9 [3,2,8,0,1,0,0,6,0,7,4] [] [] t42262 = true := by
  decide +kernel
def t42261 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t42261_ok : checkTreeNode 12 85 9 [3,2,0,0,1,0,0,6,0,7,4] [8] [] t42261 = true := by
  decide +kernel
def t21095 : CertTree := (.branch false t42286 [(2,t42287),(3,t42288),(5,t42289),(6,t42290),(7,t42291)])
theorem t21095_ok : checkTreeNode 12 85 8 [3,2,0,0,1,0,0,0,7,6,4] [] [] t21095 = true := by
  dsimp only [t21095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42286_ok,t42287_ok,t42288_ok,t42289_ok,t42290_ok,t42291_ok]
  decide +kernel
def t21094 : CertTree := (.branch false t42280 [(2,t42281),(3,t42282),(5,t42283),(6,t42284),(8,t42285)])
theorem t21094_ok : checkTreeNode 12 85 8 [3,2,0,0,1,0,0,7,0,6,4] [] [] t21094 = true := by
  dsimp only [t21094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42280_ok,t42281_ok,t42282_ok,t42283_ok,t42284_ok,t42285_ok]
  decide +kernel
def t21093 : CertTree := (.branch false t42274 [(2,t42275),(3,t42276),(5,t42277),(7,t42278),(8,t42279)])
theorem t21093_ok : checkTreeNode 12 85 8 [3,2,0,0,1,0,7,0,0,6,4] [] [] t21093 = true := by
  dsimp only [t21093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42274_ok,t42275_ok,t42276_ok,t42277_ok,t42278_ok,t42279_ok]
  decide +kernel
def t21092 : CertTree := (.advance 4 6 t42273)
theorem t21092_ok : checkTreeNode 12 85 8 [3,2,0,0,1,7,0,0,0,6,4] [] [] t21092 = true := by
  dsimp only [t21092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42273_ok]
  decide +kernel
def t21091 : CertTree := (.dual 20 [(2,p 0x175d5448314398834518828c2),(1,p 0xaa279a318a),(1,p 0x9a239ce)] [])
theorem t21091_ok : checkTreeNode 12 85 8 [3,2,0,7,1,0,0,0,0,6,4] [] [] t21091 = true := by
  decide +kernel
def t21090 : CertTree := (.dual 8 [(1,p 0x175513c731458a41852082102),(1,p 0x4d13c63182108),(2,p 0x2689e318c),(1,p 0x89e318c)] [])
theorem t21090_ok : checkTreeNode 12 85 8 [3,2,7,0,1,0,0,0,0,6,4] [] [] t21090 = true := by
  decide +kernel
def t21089 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21089_ok : checkTreeNode 12 85 8 [3,2,0,0,1,0,0,0,0,6,4] [7] [] t21089 = true := by
  decide +kernel
def t21088 : CertTree := (.branch false t42267 [(2,t42268),(3,t42269),(5,t42270),(6,t42271),(7,t42272)])
theorem t21088_ok : checkTreeNode 12 85 8 [3,2,0,0,1,0,0,0,6,7,4] [] [] t21088 = true := by
  dsimp only [t21088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42267_ok,t42268_ok,t42269_ok,t42270_ok,t42271_ok,t42272_ok]
  decide +kernel
def t21087 : CertTree := (.dual 9999 [(714,p 0x2e5a922d482e992628f34618828c2),(715,p 0x2e5a9229482268c628b1c318818c2)] [])
theorem t21087_ok : checkTreeNode 12 85 8 [3,2,0,0,1,0,0,7,6,0,4] [] [] t21087 = true := by
  decide +kernel
def t21086 : CertTree := (.dual 10000 [(833,p 0x2e5a925ca41c890628f2c518828c2),(834,p 0x2e5a924c841c78e628b1c318818c2)] [])
theorem t21086_ok : checkTreeNode 12 85 8 [3,2,0,0,1,0,7,0,6,0,4] [] [] t21086 = true := by
  decide +kernel
def t21085 : CertTree := (.dual 16 [(1,p 0x2e5a925d724e612728f34618828c2),(1,p 0x172d492678e730b1c318818c2),(1,p 0xb96a4933c739858e18c4)] [])
theorem t21085_ok : checkTreeNode 12 85 8 [3,2,0,0,1,7,0,0,6,0,4] [] [] t21085 = true := by
  decide +kernel
def t21084 : CertTree := (.dual 10003 [(577,p 0x2e5a925d74c8314398834518828c2),(449,p 0x2e5a925d33c731439882c518828c2),(192,p 0x2e5a924cf34631418c6),(577,p 0x1729492279a318a),(192,p 0xa52839ce)] [])
theorem t21084_ok : checkTreeNode 12 85 8 [3,2,0,7,1,0,0,0,6,0,4] [] [] t21084 = true := by
  decide +kernel
def t21083 : CertTree := (.dual 10001 [(222,p 0x2e5a925d544831468c41852082902),(222,p 0x2e5a925d544831468a41852082902),(223,p 0x2e5a925d344831468a41852082902),(222,p 0x2e5a925d33c731468a41852082902),(889,p 0x2e5a924d13c73142908),(222,p 0x1729492279a318a)] [])
theorem t21083_ok : checkTreeNode 12 85 8 [3,2,7,0,1,0,0,0,6,0,4] [] [] t21083 = true := by
  decide +kernel
def t21082 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t21082_ok : checkTreeNode 12 85 8 [3,2,0,0,1,0,0,0,6,0,4] [7] [] t21082 = true := by
  decide +kernel
def t21081 : CertTree := (.branch false t42261 [(2,t42262),(3,t42263),(5,t42264),(6,t42265),(8,t42266)])
theorem t21081_ok : checkTreeNode 12 85 8 [3,2,0,0,1,0,0,6,0,7,4] [] [] t21081 = true := by
  dsimp only [t21081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42261_ok,t42262_ok,t42263_ok,t42264_ok,t42265_ok,t42266_ok]
  decide +kernel
def t21080 : CertTree := (.dual 9999 [(714,p 0x2e5a922d482e992628f34618828c2),(715,p 0x2e5a9229482268c628b1c318818c2)] [])
theorem t21080_ok : checkTreeNode 12 85 8 [3,2,0,0,1,0,0,6,7,0,4] [] [] t21080 = true := by
  decide +kernel
def t21079 : CertTree := (.dual 42 [(3,p 0x2eb96940b49c992628f34518828c2),(1,p 0x2eb96940a49c890628d2c518828c2),(1,p 0x1725291a318a1c318818c2)] [])
theorem t21079_ok : checkTreeNode 12 85 8 [3,2,0,0,1,0,7,6,0,0,4] [] [] t21079 = true := by
  decide +kernel
def t21078 : CertTree := (.dual 9999 [(769,p 0x2eb96941728e612728f34618830c2),(385,p 0x1725290e18c4),(384,p 0x2a4a52),(1924,p 0x5294)] [])
theorem t21078_ok : checkTreeNode 12 85 8 [3,2,0,0,1,7,0,6,0,0,4] [] [] t21078 = true := by
  decide +kernel
def t21077 : CertTree := (.dual 10000 [(833,p 0x2eb96941344831439882c518828c2),(278,p 0x2eb96941344731431882c518828c2),(1667,p 0x1725291e318c)] [])
theorem t21077_ok : checkTreeNode 12 85 8 [3,2,0,7,1,0,0,6,0,0,4] [] [] t21077 = true := by
  decide +kernel
def t21076 : CertTree := (.dual 10000 [(1111,p 0x2eb96941344831468a41852082902),(222,p 0x175494a089e398a),(445,p 0x175494a079a318a),(222,p 0x5c94a479a318a)] [])
theorem t21076_ok : checkTreeNode 12 85 8 [3,2,7,0,1,0,0,6,0,0,4] [] [] t21076 = true := by
  decide +kernel
def t21075 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t21075_ok : checkTreeNode 12 85 8 [3,2,0,0,1,0,0,6,0,0,4] [7] [] t21075 = true := by
  decide +kernel
def t10026 : CertTree := (.branch false t21089 [(2,t21090),(3,t21091),(5,t21092),(6,t21093),(7,t21094),(8,t21095)])
theorem t10026_ok : checkTreeNode 12 85 7 [3,2,0,0,1,0,0,0,0,6,4] [] [] t10026 = true := by
  dsimp only [t10026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21089_ok,t21090_ok,t21091_ok,t21092_ok,t21093_ok,t21094_ok,t21095_ok]
  decide +kernel
def t10025 : CertTree := (.branch false t21082 [(2,t21083),(3,t21084),(5,t21085),(6,t21086),(7,t21087),(9,t21088)])
theorem t10025_ok : checkTreeNode 12 85 7 [3,2,0,0,1,0,0,0,6,0,4] [] [] t10025 = true := by
  dsimp only [t10025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21082_ok,t21083_ok,t21084_ok,t21085_ok,t21086_ok,t21087_ok,t21088_ok]
  decide +kernel
def t10024 : CertTree := (.branch false t21075 [(2,t21076),(3,t21077),(5,t21078),(6,t21079),(8,t21080),(9,t21081)])
theorem t10024_ok : checkTreeNode 12 85 7 [3,2,0,0,1,0,0,6,0,0,4] [] [] t10024 = true := by
  dsimp only [t10024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21075_ok,t21076_ok,t21077_ok,t21078_ok,t21079_ok,t21080_ok,t21081_ok]
  decide +kernel
def t10023 : CertTree := (.dual 10000 [(833,p 0x5d75ca41c890628f2c518828c2),(834,p 0x5d74c841c78e628b1c318818c2)] [])
theorem t10023_ok : checkTreeNode 12 85 7 [3,2,0,0,1,0,6,0,0,0,4] [] [] t10023 = true := by
  decide +kernel
def t10022 : CertTree := (.dual 16 [(1,p 0x5d75d724e612728f34618830c2),(1,p 0x5d74d11ce60e728d1c318818c2),(1,p 0x174c842018c6),(2,p 0x5294)] [])
theorem t10022_ok : checkTreeNode 12 85 7 [3,2,0,0,1,6,0,0,0,0,4] [] [] t10022 = true := by
  decide +kernel
def t10021 : CertTree := (.dual 10000 [(179,p 0x5d75d74c8314418834618828c2),(892,p 0x5d75d344731439882c518828c2),(1608,p 0xba689e318c)] [])
theorem t10021_ok : checkTreeNode 12 85 7 [3,2,0,6,1,0,0,0,0,0,4] [] [] t10021 = true := by
  decide +kernel
def t10020 : CertTree := (.dual 20 [(2,p 0x5d75d344831468a41852082902),(2,p 0x5d344f3463142108),(1,p 0x2e9a279a318a),(1,p 0x2e9a239ce),(2,p 0x94a439ce)] [])
theorem t10020_ok : checkTreeNode 12 85 7 [3,2,6,0,1,0,0,0,0,0,4] [] [] t10020 = true := by
  decide +kernel
def t10019 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t10019_ok : checkTreeNode 12 85 7 [3,2,0,0,1,0,0,0,0,0,4] [6] [] t10019 = true := by
  decide +kernel
def t4020 : CertTree := (.branch false t10019 [(2,t10020),(3,t10021),(5,t10022),(6,t10023),(7,t10024),(8,t10025),(9,t10026)])
theorem t4020_ok : checkTreeNode 12 85 6 [3,2,0,0,1,0,0,0,0,0,4] [] [] t4020 = true := by
  dsimp only [t4020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10019_ok,t10020_ok,t10021_ok,t10022_ok,t10023_ok,t10024_ok,t10025_ok,t10026_ok]
  decide +kernel
def t1348 : CertTree := (.advance 0 2 t4020)
theorem t1348_ok : checkTreeNode 12 85 5 [3,2,0,0,1,0,0,0,0,0,4] [] [] t1348 = true := by
  dsimp only [t1348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4020_ok]
  decide +kernel
def t1347 : CertTree := (.dual 10001 [(714,p 0x172d6a2ebae890628f34618828c2),(715,p 0x172d6a2eaa278e628b1c318818c2),(4285,p 0x5ad6)] [])
theorem t1347_ok : checkTreeNode 12 85 5 [3,2,0,0,1,0,0,0,0,4,0] [] [] t1347 = true := by
  decide +kernel
def t1346 : CertTree := (.dual 10000 [(588,p 0x175cb524bae992628f34518828c2),(196,p 0x175cb524baa78e628f2c518828c2),(785,p 0x175cb52499e78c628b1c318818c2),(784,p 0x2e5294),(3137,p 0x5ad6)] [])
theorem t1346_ok : checkTreeNode 12 85 5 [3,2,0,0,1,0,0,0,4,0,0] [] [] t1346 = true := by
  decide +kernel
def t1345 : CertTree := (.dual 10000 [(833,p 0x175d72d282a890628d2c518828c2),(417,p 0x175d72d282a890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t1345_ok : checkTreeNode 12 85 5 [3,2,0,0,1,0,0,4,0,0,0] [] [] t1345 = true := by
  decide +kernel
def t1344 : CertTree := (.dual 10000 [(833,p 0x175d75cb41c890628f2c518828c2),(834,p 0x175d744841c78e628b1c318818c2),(3333,p 0x5ad6)] [])
theorem t1344_ok : checkTreeNode 12 85 5 [3,2,0,0,1,0,4,0,0,0,0] [] [] t1344 = true := by
  decide +kernel
def t1343 : CertTree := (.conflictDup 0 2 4 6)
theorem t1343_ok : checkTreeNode 12 85 5 [3,2,0,0,1,4,0,0,0,0,0] [] [] t1343 = true := by
  decide +kernel
def t1342 : CertTree := (.conflictDup 0 2 3 5)
theorem t1342_ok : checkTreeNode 12 85 5 [3,2,0,4,1,0,0,0,0,0,0] [] [] t1342 = true := by
  decide +kernel
def t1341 : CertTree := (.dual 40 [(2,p 0x175d75d344731468a41852082902),(1,p 0x175d75d344731468a41842082102),(3,p 0x175d74d144731458841842082102),(1,p 0xbae9a689e318a),(4,p 0x2eba689e318c)] [])
theorem t1341_ok : checkTreeNode 12 85 5 [3,2,4,0,1,0,0,0,0,0,0] [] [] t1341 = true := by
  decide +kernel
def t1340 : CertTree := (.dual 48 [(2,p 0x2ebaebae990628f34518828c2),(1,p 0x2ebaeba688e628d2c418820c2),(2,p 0x2ebaeba288e628d24418820c2),(3,p 0x2ebae8a278c628b1c318818c2),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t1340_ok : checkTreeNode 12 85 5 [3,2,0,0,1,0,0,0,0,0,0] [4] [] t1340 = true := by
  decide +kernel
def t329 : CertTree := (.dual 10001 [(714,p 0x2e5ad45d75d120c51e68c310b),(715,p 0x2e5ad45d544f1cc5163863107),(4285,p 0x16b583)] [])
theorem t329_ok : checkTreeNode 12 85 4 [0,2,0,0,1,0,0,0,0,3,0] [] [] t329 = true := by
  decide +kernel
def t328 : CertTree := (.dual 10003 [(93,p 0x2eb96a4975d324c51e68a310b),(561,p 0x2eb96a4975d320c51e68a310b),(94,p 0x2eb96a4975d320c51e58a310b),(327,p 0x2eb96a4933cf1cc5163863107),(514,p 0x2eb96a4933cd18c5163863107),(93,p 0x2eb96a48f3463145863185),(94,p 0x5d729490e7385),(3271,p 0x16b583)] [])
theorem t328_ok : checkTreeNode 12 85 4 [0,2,0,0,1,0,0,0,3,0,0] [] [] t328 = true := by
  decide +kernel
def t327 : CertTree := (.dual 10000 [(345,p 0x2ebae5a505d120c51a68a310b),(345,p 0x2ebae5a5055120c51a58a310b),(689,p 0x2ebae5a5045120c51a5863107),(690,p 0xb94a503),(3448,p 0x16b583)] [])
theorem t327_ok : checkTreeNode 12 85 4 [0,2,0,0,1,0,0,3,0,0,0] [] [] t327 = true := by
  decide +kernel
def t326 : CertTree := (.dual 10000 [(106,p 0x2ebaeb9683972cc52288e310f),(639,p 0x2ebaeb96839120c51e58a310b),(851,p 0x2ebae890838f18c5163863107),(106,p 0x2eb929485),(3298,p 0x16b583)] [])
theorem t326_ok : checkTreeNode 12 85 4 [0,2,0,0,1,0,3,0,0,0,0] [] [] t326 = true := by
  decide +kernel
def t325 : CertTree := (.dual 10003 [(349,p 0x2ebaebae59cc2ce52268c310d),(297,p 0x2ebaeba241cc20e51a68c310d),(78,p 0x2ebaeba239cc1ce51a3863107),(658,p 0x175d74511ce6163863107),(13,p 0x5d75484203863107),(259,p 0xbaea908405),(13,p 0x172d4a108405),(3333,p 0x16b583)] [])
theorem t325_ok : checkTreeNode 12 85 4 [0,2,0,0,1,3,0,0,0,0,0] [] [] t325 = true := by
  decide +kernel
def t324 : CertTree := (.dual 10003 [(81,p 0x2ebaebae990628731068c310d),(651,p 0x2ebaebae990628731068a310b),(81,p 0x2ebaeba688e628731068a310b),(163,p 0x2ebaeba688e62863105883109),(81,p 0x2ebaea9e78e62863105883109),(163,p 0xbae5a523cd18c50c6205),(4552,p 0x16b583)] [])
theorem t324_ok : checkTreeNode 12 85 4 [0,2,0,3,1,0,0,0,0,0,0] [] [] t324 = true := by
  decide +kernel
def t323 : CertTree := (.dual 10000 [(588,p 0x2ebaebae990628f18830a410b),(294,p 0x2ebaebaa890628d18830a410b),(147,p 0x175d74513c731458a4187),(368,p 0x2ebae89e68c6287),(221,p 0x2eba689e68c6287),(735,p 0xb94a503),(2647,p 0x16b583)] [])
theorem t323_ok : checkTreeNode 12 85 4 [0,2,3,0,1,0,0,0,0,0,0] [] [] t323 = true := by
  decide +kernel
def t322 : CertTree := (.branch false t1340 [(2,t1341),(3,t1342),(5,t1343),(6,t1344),(7,t1345),(8,t1346),(9,t1347),(10,t1348)])
theorem t322_ok : checkTreeNode 12 85 4 [3,2,0,0,1,0,0,0,0,0,0] [] [] t322 = true := by
  dsimp only [t322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1340_ok,t1341_ok,t1342_ok,t1343_ok,t1344_ok,t1345_ok,t1346_ok,t1347_ok,t1348_ok]
  decide +kernel
end Pure12L85
