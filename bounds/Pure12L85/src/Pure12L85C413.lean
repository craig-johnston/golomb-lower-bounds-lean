import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207939 : CertTree := (.conflictDup 5 7 8 11)
theorem t207939_ok : checkTreeNode 12 85 15 [3,4,0,11,1,9,13,5,14,6,2] [] [] t207939 = true := by
  decide +kernel
def t207938 : CertTree := (.conflictDup 1 3 6 8)
theorem t207938_ok : checkTreeNode 12 85 15 [3,4,14,11,1,9,13,5,0,6,2] [] [] t207938 = true := by
  decide +kernel
def t207937 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207937_ok : checkTreeNode 12 85 15 [3,4,0,11,1,9,13,5,0,6,2] [14] [] t207937 = true := by
  decide +kernel
def t207936 : CertTree := (.conflictDup 4 7 8 11)
theorem t207936_ok : checkTreeNode 12 85 15 [3,4,9,0,1,11,10,5,14,6,2] [] [] t207936 = true := by
  decide +kernel
def t207935 : CertTree := (.conflictDup 3 5 6 8)
theorem t207935_ok : checkTreeNode 12 85 15 [3,4,9,14,1,11,10,5,0,6,2] [] [] t207935 = true := by
  decide +kernel
def t207934 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207934_ok : checkTreeNode 12 85 15 [3,4,9,0,1,11,10,5,0,6,2] [14] [] t207934 = true := by
  decide +kernel
def t207933 : CertTree := (.conflictDup 4 7 7 11)
theorem t207933_ok : checkTreeNode 12 85 15 [3,4,9,0,1,10,14,5,12,6,2] [] [] t207933 = true := by
  decide +kernel
def t207932 : CertTree := (.conflictDup 3 6 7 11)
theorem t207932_ok : checkTreeNode 12 85 15 [3,4,9,14,1,10,0,5,12,6,2] [] [] t207932 = true := by
  decide +kernel
def t207931 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207931_ok : checkTreeNode 12 85 15 [3,4,9,0,1,10,0,5,12,6,2] [14] [] t207931 = true := by
  decide +kernel
def t207930 : CertTree := (.conflictDup 5 7 8 11)
theorem t207930_ok : checkTreeNode 12 85 15 [3,4,9,0,1,10,12,5,14,6,2] [] [] t207930 = true := by
  decide +kernel
def t207929 : CertTree := (.conflictDup 1 4 5 8)
theorem t207929_ok : checkTreeNode 12 85 15 [3,4,9,14,1,10,12,5,0,6,2] [] [] t207929 = true := by
  decide +kernel
def t207928 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207928_ok : checkTreeNode 12 85 15 [3,4,9,0,1,10,12,5,0,6,2] [14] [] t207928 = true := by
  decide +kernel
def t207927 : CertTree := (.conflictDup 4 7 7 11)
theorem t207927_ok : checkTreeNode 12 85 15 [3,4,13,0,1,8,14,5,6,10,2] [] [] t207927 = true := by
  decide +kernel
def t207926 : CertTree := (.conflictDup 3 6 7 11)
theorem t207926_ok : checkTreeNode 12 85 15 [3,4,13,14,1,8,0,5,6,10,2] [] [] t207926 = true := by
  decide +kernel
def t207925 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207925_ok : checkTreeNode 12 85 15 [3,4,13,0,1,8,0,5,6,10,2] [14] [] t207925 = true := by
  decide +kernel
def t201296 : CertTree := (.conflictDup 3 6 8 11)
theorem t201296_ok : checkTreeNode 12 85 14 [3,4,0,11,1,9,0,5,13,6,2] [] [] t201296 = true := by
  decide +kernel
def t201295 : CertTree := (.branch false t207937 [(2,t207938),(8,t207939)])
theorem t201295_ok : checkTreeNode 12 85 14 [3,4,0,11,1,9,13,5,0,6,2] [] [] t201295 = true := by
  dsimp only [t201295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207937_ok,t207938_ok,t207939_ok]
  decide +kernel
def t201294 : CertTree := (.dual 7 [(1,p 0x5cb4a0890730839439c8)] [])
theorem t201294_ok : checkTreeNode 12 85 14 [3,4,13,11,1,9,0,5,0,6,2] [] [] t201294 = true := by
  decide +kernel
def t201293 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201293_ok : checkTreeNode 12 85 14 [3,4,0,11,1,9,0,5,0,6,2] [13] [] t201293 = true := by
  decide +kernel
def t201292 : CertTree := (.conflictDup 5 7 8 11)
theorem t201292_ok : checkTreeNode 12 85 14 [3,4,11,0,1,9,12,5,13,6,2] [] [] t201292 = true := by
  decide +kernel
def t201291 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e)] [])
theorem t201291_ok : checkTreeNode 12 85 14 [3,4,11,13,1,9,12,5,0,6,2] [] [] t201291 = true := by
  decide +kernel
def t201290 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201290_ok : checkTreeNode 12 85 14 [3,4,11,0,1,9,12,5,0,6,2] [13] [] t201290 = true := by
  decide +kernel
def t201289 : CertTree := (.conflictDup 3 6 8 11)
theorem t201289_ok : checkTreeNode 12 85 14 [3,4,0,9,1,11,0,5,13,6,2] [] [] t201289 = true := by
  decide +kernel
def t201288 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e34518828c2)] [])
theorem t201288_ok : checkTreeNode 12 85 14 [3,4,0,9,1,11,13,5,0,6,2] [] [] t201288 = true := by
  decide +kernel
def t201287 : CertTree := (.dual 7 [(1,p 0x5cb4a0890730839439c8)] [])
theorem t201287_ok : checkTreeNode 12 85 14 [3,4,13,9,1,11,0,5,0,6,2] [] [] t201287 = true := by
  decide +kernel
def t201286 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201286_ok : checkTreeNode 12 85 14 [3,4,0,9,1,11,0,5,0,6,2] [13] [] t201286 = true := by
  decide +kernel
def t201285 : CertTree := (.branch false t207934 [(3,t207935),(8,t207936)])
theorem t201285_ok : checkTreeNode 12 85 14 [3,4,9,0,1,11,10,5,0,6,2] [] [] t201285 = true := by
  dsimp only [t201285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207934_ok,t207935_ok,t207936_ok]
  decide +kernel
def t201284 : CertTree := (.branch false t207931 [(3,t207932),(6,t207933)])
theorem t201284_ok : checkTreeNode 12 85 14 [3,4,9,0,1,10,0,5,12,6,2] [] [] t201284 = true := by
  dsimp only [t201284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207931_ok,t207932_ok,t207933_ok]
  decide +kernel
def t201283 : CertTree := (.branch false t207928 [(3,t207929),(8,t207930)])
theorem t201283_ok : checkTreeNode 12 85 14 [3,4,9,0,1,10,12,5,0,6,2] [] [] t201283 = true := by
  dsimp only [t201283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207928_ok,t207929_ok,t207930_ok]
  decide +kernel
def t201282 : CertTree := (.conflictDup 6 8 8 11)
theorem t201282_ok : checkTreeNode 12 85 14 [3,4,0,0,1,8,13,5,6,10,2] [] [] t201282 = true := by
  decide +kernel
def t201281 : CertTree := (.dual 9997 [(833,p 0xb92730939439c834618828c2),(834,p 0x18c6)] [])
theorem t201281_ok : checkTreeNode 12 85 14 [3,4,0,13,1,8,0,5,6,10,2] [] [] t201281 = true := by
  decide +kernel
def t201280 : CertTree := (.branch false t207925 [(3,t207926),(6,t207927)])
theorem t201280_ok : checkTreeNode 12 85 14 [3,4,13,0,1,8,0,5,6,10,2] [] [] t201280 = true := by
  dsimp only [t201280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207925_ok,t207926_ok,t207927_ok]
  decide +kernel
def t201279 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t201279_ok : checkTreeNode 12 85 14 [3,4,0,0,1,8,0,5,6,10,2] [13] [] t201279 = true := by
  decide +kernel
def t201278 : CertTree := (.conflictDup 3 6 8 11)
theorem t201278_ok : checkTreeNode 12 85 14 [3,4,0,9,1,11,5,0,13,6,2] [] [] t201278 = true := by
  decide +kernel
def t201277 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e34518828c2)] [])
theorem t201277_ok : checkTreeNode 12 85 14 [3,4,0,9,1,11,5,13,0,6,2] [] [] t201277 = true := by
  decide +kernel
def t201276 : CertTree := (.conflictDup 1 3 4 7)
theorem t201276_ok : checkTreeNode 12 85 14 [3,4,13,9,1,11,5,0,0,6,2] [] [] t201276 = true := by
  decide +kernel
def t201275 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t201275_ok : checkTreeNode 12 85 14 [3,4,0,9,1,11,5,0,0,6,2] [13] [] t201275 = true := by
  decide +kernel
def t185905 : CertTree := (.conflictDup 4 7 8 11)
theorem t185905_ok : checkTreeNode 12 85 13 [3,4,0,0,1,10,9,5,12,6,2] [] [] t185905 = true := by
  decide +kernel
def t185904 : CertTree := (.dual 11 [(1,p 0x172d281693894984a4a34618828c2)] [])
theorem t185904_ok : checkTreeNode 12 85 13 [3,4,0,12,1,10,9,5,0,6,2] [] [] t185904 = true := by
  decide +kernel
def t185903 : CertTree := (.conflictDup 0 3 5 7)
theorem t185903_ok : checkTreeNode 12 85 13 [3,4,12,0,1,10,9,5,0,6,2] [] [] t185903 = true := by
  decide +kernel
def t185902 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185902_ok : checkTreeNode 12 85 13 [3,4,0,0,1,10,9,5,0,6,2] [12] [] t185902 = true := by
  decide +kernel
def t185901 : CertTree := (.conflictDup 6 8 8 10)
theorem t185901_ok : checkTreeNode 12 85 13 [3,4,0,0,1,9,12,5,11,6,2] [] [] t185901 = true := by
  decide +kernel
def t185900 : CertTree := (.conflictDup 3 6 7 10)
theorem t185900_ok : checkTreeNode 12 85 13 [3,4,0,12,1,9,0,5,11,6,2] [] [] t185900 = true := by
  decide +kernel
def t185899 : CertTree := (.conflictDup 0 3 8 11)
theorem t185899_ok : checkTreeNode 12 85 13 [3,4,12,0,1,9,0,5,11,6,2] [] [] t185899 = true := by
  decide +kernel
def t185898 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185898_ok : checkTreeNode 12 85 13 [3,4,0,0,1,9,0,5,11,6,2] [12] [] t185898 = true := by
  decide +kernel
def t185897 : CertTree := (.conflictDup 5 7 8 11)
theorem t185897_ok : checkTreeNode 12 85 13 [3,4,0,0,1,9,11,5,12,6,2] [] [] t185897 = true := by
  decide +kernel
def t185896 : CertTree := (.dual 11 [(1,p 0x172d281693894984a4a34618828c2)] [])
theorem t185896_ok : checkTreeNode 12 85 13 [3,4,0,12,1,9,11,5,0,6,2] [] [] t185896 = true := by
  decide +kernel
def t185895 : CertTree := (.conflictDup 1 3 6 8)
theorem t185895_ok : checkTreeNode 12 85 13 [3,4,12,0,1,9,11,5,0,6,2] [] [] t185895 = true := by
  decide +kernel
def t185894 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185894_ok : checkTreeNode 12 85 13 [3,4,0,0,1,9,11,5,0,6,2] [12] [] t185894 = true := by
  decide +kernel
def t185893 : CertTree := (.branch false t201293 [(2,t201294),(6,t201295),(8,t201296)])
theorem t185893_ok : checkTreeNode 12 85 13 [3,4,0,11,1,9,0,5,0,6,2] [] [] t185893 = true := by
  dsimp only [t185893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201293_ok,t201294_ok,t201295_ok,t201296_ok]
  decide +kernel
def t185892 : CertTree := (.conflictDup 0 3 8 10)
theorem t185892_ok : checkTreeNode 12 85 13 [3,4,11,0,1,9,0,5,12,6,2] [] [] t185892 = true := by
  decide +kernel
def t185891 : CertTree := (.branch false t201290 [(3,t201291),(8,t201292)])
theorem t185891_ok : checkTreeNode 12 85 13 [3,4,11,0,1,9,12,5,0,6,2] [] [] t185891 = true := by
  dsimp only [t185891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201290_ok,t201291_ok,t201292_ok]
  decide +kernel
def t185890 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185890_ok : checkTreeNode 12 85 13 [3,4,11,12,1,9,0,5,0,6,2] [] [] t185890 = true := by
  decide +kernel
def t185889 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185889_ok : checkTreeNode 12 85 13 [3,4,11,0,1,9,0,5,0,6,2] [12] [] t185889 = true := by
  decide +kernel
def t185888 : CertTree := (.conflictDup 6 8 8 10)
theorem t185888_ok : checkTreeNode 12 85 13 [3,4,0,9,1,0,12,5,11,6,2] [] [] t185888 = true := by
  decide +kernel
def t185887 : CertTree := (.conflictDup 3 6 7 10)
theorem t185887_ok : checkTreeNode 12 85 13 [3,4,0,9,1,12,0,5,11,6,2] [] [] t185887 = true := by
  decide +kernel
def t185886 : CertTree := (.conflictDup 0 3 8 11)
theorem t185886_ok : checkTreeNode 12 85 13 [3,4,12,9,1,0,0,5,11,6,2] [] [] t185886 = true := by
  decide +kernel
def t185885 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t185885_ok : checkTreeNode 12 85 13 [3,4,0,9,1,0,0,5,11,6,2] [12] [] t185885 = true := by
  decide +kernel
def t185884 : CertTree := (.branch false t201286 [(2,t201287),(6,t201288),(8,t201289)])
theorem t185884_ok : checkTreeNode 12 85 13 [3,4,0,9,1,11,0,5,0,6,2] [] [] t185884 = true := by
  dsimp only [t185884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201286_ok,t201287_ok,t201288_ok,t201289_ok]
  decide +kernel
def t185883 : CertTree := (.advance 1 3 t201285)
theorem t185883_ok : checkTreeNode 12 85 13 [3,4,9,0,1,11,10,5,0,6,2] [] [] t185883 = true := by
  dsimp only [t185883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201285_ok]
  decide +kernel
def t185882 : CertTree := (.advance 1 3 t201284)
theorem t185882_ok : checkTreeNode 12 85 13 [3,4,9,0,1,10,0,5,12,6,2] [] [] t185882 = true := by
  dsimp only [t185882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201284_ok]
  decide +kernel
def t185881 : CertTree := (.advance 1 3 t201283)
theorem t185881_ok : checkTreeNode 12 85 13 [3,4,9,0,1,10,12,5,0,6,2] [] [] t185881 = true := by
  dsimp only [t185881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201283_ok]
  decide +kernel
def t185880 : CertTree := (.conflictDup 1 3 3 5)
theorem t185880_ok : checkTreeNode 12 85 13 [3,4,9,12,1,10,0,5,0,6,2] [] [] t185880 = true := by
  decide +kernel
def t185879 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185879_ok : checkTreeNode 12 85 13 [3,4,9,0,1,10,0,5,0,6,2] [12] [] t185879 = true := by
  decide +kernel
def t185878 : CertTree := (.branch false t201279 [(2,t201280),(3,t201281),(6,t201282)])
theorem t185878_ok : checkTreeNode 12 85 13 [3,4,0,0,1,8,0,5,6,10,2] [] [] t185878 = true := by
  dsimp only [t185878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201279_ok,t201280_ok,t201281_ok,t201282_ok]
  decide +kernel
def t185877 : CertTree := (.dual 9 [(1,p 0x44831468a41852082902),(1,p 0x1a318a)] [])
theorem t185877_ok : checkTreeNode 12 85 13 [3,4,9,0,1,0,6,5,12,8,2] [] [] t185877 = true := by
  decide +kernel
def t185876 : CertTree := (.conflictDup 1 3 4 6)
theorem t185876_ok : checkTreeNode 12 85 13 [3,4,9,0,1,12,6,5,0,8,2] [] [] t185876 = true := by
  decide +kernel
def t185875 : CertTree := (.conflictDup 1 3 3 5)
theorem t185875_ok : checkTreeNode 12 85 13 [3,4,9,12,1,0,6,5,0,8,2] [] [] t185875 = true := by
  decide +kernel
def t185874 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185874_ok : checkTreeNode 12 85 13 [3,4,9,0,1,0,6,5,0,8,2] [12] [] t185874 = true := by
  decide +kernel
def t185873 : CertTree := (.conflictDup 6 8 8 11)
theorem t185873_ok : checkTreeNode 12 85 13 [3,4,0,10,1,0,5,12,9,6,2] [] [] t185873 = true := by
  decide +kernel
def t185872 : CertTree := (.conflictDup 5 7 8 11)
theorem t185872_ok : checkTreeNode 12 85 13 [3,4,0,10,1,12,5,0,9,6,2] [] [] t185872 = true := by
  decide +kernel
def t185871 : CertTree := (.dual 6 [(1,p 0x2e4a0e3c73143988)] [])
theorem t185871_ok : checkTreeNode 12 85 13 [3,4,12,10,1,0,5,0,9,6,2] [] [] t185871 = true := by
  decide +kernel
def t185870 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185870_ok : checkTreeNode 12 85 13 [3,4,0,10,1,0,5,0,9,6,2] [12] [] t185870 = true := by
  decide +kernel
def t185869 : CertTree := (.dual 10002 [(654,p 0xf34518828c2),(94,p 0xf2c518828c2),(841,p 0xb1c318818c2),(93,p 0x1618c6)] [])
theorem t185869_ok : checkTreeNode 12 85 13 [3,4,0,0,1,10,5,9,12,6,2] [] [] t185869 = true := by
  decide +kernel
def t185868 : CertTree := (.dual 10003 [(566,p 0x172d2816938b4985a4a3c718830c2),(189,p 0x5cb4a0524e34618828c2)] [])
theorem t185868_ok : checkTreeNode 12 85 13 [3,4,0,12,1,10,5,9,0,6,2] [] [] t185868 = true := by
  decide +kernel
def t185867 : CertTree := (.conflictDup 1 3 4 7)
theorem t185867_ok : checkTreeNode 12 85 13 [3,4,12,0,1,10,5,9,0,6,2] [] [] t185867 = true := by
  decide +kernel
def t185866 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185866_ok : checkTreeNode 12 85 13 [3,4,0,0,1,10,5,9,0,6,2] [12] [] t185866 = true := by
  decide +kernel
def t185865 : CertTree := (.conflictDup 6 8 8 10)
theorem t185865_ok : checkTreeNode 12 85 13 [3,4,0,9,1,0,5,12,11,6,2] [] [] t185865 = true := by
  decide +kernel
def t185864 : CertTree := (.conflictDup 5 7 8 10)
theorem t185864_ok : checkTreeNode 12 85 13 [3,4,0,9,1,12,5,0,11,6,2] [] [] t185864 = true := by
  decide +kernel
def t185863 : CertTree := (.conflictDup 0 3 8 11)
theorem t185863_ok : checkTreeNode 12 85 13 [3,4,12,9,1,0,5,0,11,6,2] [] [] t185863 = true := by
  decide +kernel
def t185862 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185862_ok : checkTreeNode 12 85 13 [3,4,0,9,1,0,5,0,11,6,2] [12] [] t185862 = true := by
  decide +kernel
def t185861 : CertTree := (.branch false t201275 [(2,t201276),(7,t201277),(8,t201278)])
theorem t185861_ok : checkTreeNode 12 85 13 [3,4,0,9,1,11,5,0,0,6,2] [] [] t185861 = true := by
  dsimp only [t185861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201275_ok,t201276_ok,t201277_ok,t201278_ok]
  decide +kernel
def t185860 : CertTree := (.conflictDup 5 7 8 10)
theorem t185860_ok : checkTreeNode 12 85 13 [3,4,9,0,1,12,5,10,11,6,2] [] [] t185860 = true := by
  decide +kernel
def t185859 : CertTree := (.conflictDup 0 5 7 11)
theorem t185859_ok : checkTreeNode 12 85 13 [3,4,9,12,1,0,5,10,11,6,2] [] [] t185859 = true := by
  decide +kernel
def t185858 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t185858_ok : checkTreeNode 12 85 13 [3,4,9,0,1,0,5,10,11,6,2] [12] [] t185858 = true := by
  decide +kernel
def t185857 : CertTree := (.dual 9 [(1,p 0x44831468a41852082902),(1,p 0x1a318a)] [])
theorem t185857_ok : checkTreeNode 12 85 13 [3,4,9,0,1,0,5,6,12,8,2] [] [] t185857 = true := by
  decide +kernel
def t185856 : CertTree := (.conflictDup 1 3 4 6)
theorem t185856_ok : checkTreeNode 12 85 13 [3,4,9,0,1,12,5,6,0,8,2] [] [] t185856 = true := by
  decide +kernel
def t185855 : CertTree := (.conflictDup 1 3 3 5)
theorem t185855_ok : checkTreeNode 12 85 13 [3,4,9,12,1,0,5,6,0,8,2] [] [] t185855 = true := by
  decide +kernel
def t185854 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185854_ok : checkTreeNode 12 85 13 [3,4,9,0,1,0,5,6,0,8,2] [12] [] t185854 = true := by
  decide +kernel
def t185853 : CertTree := (.conflictDup 6 8 8 10)
theorem t185853_ok : checkTreeNode 12 85 13 [3,4,6,0,1,0,5,12,8,9,2] [] [] t185853 = true := by
  decide +kernel
def t185852 : CertTree := (.conflictDup 5 7 8 10)
theorem t185852_ok : checkTreeNode 12 85 13 [3,4,6,0,1,12,5,0,8,9,2] [] [] t185852 = true := by
  decide +kernel
def t185851 : CertTree := (.conflictDup 2 5 8 11)
theorem t185851_ok : checkTreeNode 12 85 13 [3,4,6,12,1,0,5,0,8,9,2] [] [] t185851 = true := by
  decide +kernel
def t185850 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t185850_ok : checkTreeNode 12 85 13 [3,4,6,0,1,0,5,0,8,9,2] [12] [] t185850 = true := by
  decide +kernel
def t157044 : CertTree := (.branch false t185902 [(2,t185903),(3,t185904),(8,t185905)])
theorem t157044_ok : checkTreeNode 12 85 12 [3,4,0,0,1,10,9,5,0,6,2] [] [] t157044 = true := by
  dsimp only [t157044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185902_ok,t185903_ok,t185904_ok,t185905_ok]
  decide +kernel
def t157043 : CertTree := (.branch false t185898 [(2,t185899),(3,t185900),(6,t185901)])
theorem t157043_ok : checkTreeNode 12 85 12 [3,4,0,0,1,9,0,5,11,6,2] [] [] t157043 = true := by
  dsimp only [t157043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185898_ok,t185899_ok,t185900_ok,t185901_ok]
  decide +kernel
def t157042 : CertTree := (.branch false t185894 [(2,t185895),(3,t185896),(8,t185897)])
theorem t157042_ok : checkTreeNode 12 85 12 [3,4,0,0,1,9,11,5,0,6,2] [] [] t157042 = true := by
  dsimp only [t157042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185894_ok,t185895_ok,t185896_ok,t185897_ok]
  decide +kernel
def t157041 : CertTree := (.advance 3 5 t185893)
theorem t157041_ok : checkTreeNode 12 85 12 [3,4,0,11,1,9,0,5,0,6,2] [] [] t157041 = true := by
  dsimp only [t157041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185893_ok]
  decide +kernel
def t157040 : CertTree := (.branch false t185889 [(3,t185890),(6,t185891),(8,t185892)])
theorem t157040_ok : checkTreeNode 12 85 12 [3,4,11,0,1,9,0,5,0,6,2] [] [] t157040 = true := by
  dsimp only [t157040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185889_ok,t185890_ok,t185891_ok,t185892_ok]
  decide +kernel
def t157039 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157039_ok : checkTreeNode 12 85 12 [3,4,0,0,1,9,0,5,0,6,2] [11] [] t157039 = true := by
  decide +kernel
def t157038 : CertTree := (.branch false t185885 [(2,t185886),(5,t185887),(6,t185888)])
theorem t157038_ok : checkTreeNode 12 85 12 [3,4,0,9,1,0,0,5,11,6,2] [] [] t157038 = true := by
  dsimp only [t157038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185885_ok,t185886_ok,t185887_ok,t185888_ok]
  decide +kernel
def t157037 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t157037_ok : checkTreeNode 12 85 12 [3,4,0,9,1,0,11,5,0,6,2] [] [] t157037 = true := by
  decide +kernel
def t157036 : CertTree := (.advance 4 6 t185884)
theorem t157036_ok : checkTreeNode 12 85 12 [3,4,0,9,1,11,0,5,0,6,2] [] [] t157036 = true := by
  dsimp only [t157036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185884_ok]
  decide +kernel
def t157035 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t157035_ok : checkTreeNode 12 85 12 [3,4,11,9,1,0,0,5,0,6,2] [] [] t157035 = true := by
  decide +kernel
def t157034 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t157034_ok : checkTreeNode 12 85 12 [3,4,0,9,1,0,0,5,0,6,2] [11] [] t157034 = true := by
  decide +kernel
def t157033 : CertTree := (.conflictDup 0 3 7 9)
theorem t157033_ok : checkTreeNode 12 85 12 [3,4,9,0,1,0,10,5,11,6,2] [] [] t157033 = true := by
  decide +kernel
def t157032 : CertTree := (.advance 4 6 t185883)
theorem t157032_ok : checkTreeNode 12 85 12 [3,4,9,0,1,11,10,5,0,6,2] [] [] t157032 = true := by
  dsimp only [t157032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185883_ok]
  decide +kernel
def t157031 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t157031_ok : checkTreeNode 12 85 12 [3,4,9,11,1,0,10,5,0,6,2] [] [] t157031 = true := by
  decide +kernel
def t157030 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157030_ok : checkTreeNode 12 85 12 [3,4,9,0,1,0,10,5,0,6,2] [11] [] t157030 = true := by
  decide +kernel
def t157029 : CertTree := (.branch false t185879 [(3,t185880),(6,t185881),(8,t185882)])
theorem t157029_ok : checkTreeNode 12 85 12 [3,4,9,0,1,10,0,5,0,6,2] [] [] t157029 = true := by
  dsimp only [t157029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185879_ok,t185880_ok,t185881_ok,t185882_ok]
  decide +kernel
def t157028 : CertTree := (.advance 9 11 t185878)
theorem t157028_ok : checkTreeNode 12 85 12 [3,4,0,0,1,8,0,5,6,10,2] [] [] t157028 = true := by
  dsimp only [t157028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185878_ok]
  decide +kernel
def t157027 : CertTree := (.branch false t185874 [(3,t185875),(5,t185876),(8,t185877)])
theorem t157027_ok : checkTreeNode 12 85 12 [3,4,9,0,1,0,6,5,0,8,2] [] [] t157027 = true := by
  dsimp only [t157027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185874_ok,t185875_ok,t185876_ok,t185877_ok]
  decide +kernel
def t157026 : CertTree := (.branch false t185870 [(2,t185871),(5,t185872),(7,t185873)])
theorem t157026_ok : checkTreeNode 12 85 12 [3,4,0,10,1,0,5,0,9,6,2] [] [] t157026 = true := by
  dsimp only [t157026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185870_ok,t185871_ok,t185872_ok,t185873_ok]
  decide +kernel
def t157025 : CertTree := (.conflictDup 5 7 8 10)
theorem t157025_ok : checkTreeNode 12 85 12 [3,4,0,0,1,11,5,9,10,6,2] [] [] t157025 = true := by
  decide +kernel
def t157024 : CertTree := (.dual 25 [(1,p 0x4c831439882c518828c2),(1,p 0x4c831439882c518820c2),(1,p 0x44731439882c518820c2)] [])
theorem t157024_ok : checkTreeNode 12 85 12 [3,4,0,11,1,0,5,9,10,6,2] [] [] t157024 = true := by
  decide +kernel
def t157023 : CertTree := (.conflictDup 0 3 8 11)
theorem t157023_ok : checkTreeNode 12 85 12 [3,4,11,0,1,0,5,9,10,6,2] [] [] t157023 = true := by
  decide +kernel
def t157022 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t157022_ok : checkTreeNode 12 85 12 [3,4,0,0,1,0,5,9,10,6,2] [11] [] t157022 = true := by
  decide +kernel
def t157021 : CertTree := (.branch false t185866 [(2,t185867),(3,t185868),(8,t185869)])
theorem t157021_ok : checkTreeNode 12 85 12 [3,4,0,0,1,10,5,9,0,6,2] [] [] t157021 = true := by
  dsimp only [t157021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185866_ok,t185867_ok,t185868_ok,t185869_ok]
  decide +kernel
def t157020 : CertTree := (.branch false t185862 [(2,t185863),(5,t185864),(7,t185865)])
theorem t157020_ok : checkTreeNode 12 85 12 [3,4,0,9,1,0,5,0,11,6,2] [] [] t157020 = true := by
  dsimp only [t157020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185862_ok,t185863_ok,t185864_ok,t185865_ok]
  decide +kernel
def t157019 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t157019_ok : checkTreeNode 12 85 12 [3,4,0,9,1,0,5,11,0,6,2] [] [] t157019 = true := by
  decide +kernel
def t157018 : CertTree := (.advance 4 6 t185861)
theorem t157018_ok : checkTreeNode 12 85 12 [3,4,0,9,1,11,5,0,0,6,2] [] [] t157018 = true := by
  dsimp only [t157018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185861_ok]
  decide +kernel
def t157017 : CertTree := (.dual 9 [(1,p 0x175ca41c89062873103186)] [])
theorem t157017_ok : checkTreeNode 12 85 12 [3,4,11,9,1,0,5,0,0,6,2] [] [] t157017 = true := by
  decide +kernel
def t157016 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t157016_ok : checkTreeNode 12 85 12 [3,4,0,9,1,0,5,0,0,6,2] [11] [] t157016 = true := by
  decide +kernel
def t157015 : CertTree := (.branch false t185858 [(3,t185859),(5,t185860)])
theorem t157015_ok : checkTreeNode 12 85 12 [3,4,9,0,1,0,5,10,11,6,2] [] [] t157015 = true := by
  dsimp only [t157015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185858_ok,t185859_ok,t185860_ok]
  decide +kernel
def t157014 : CertTree := (.conflictDup 0 3 5 7)
theorem t157014_ok : checkTreeNode 12 85 12 [3,4,9,0,1,11,5,10,0,6,2] [] [] t157014 = true := by
  decide +kernel
def t157013 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t157013_ok : checkTreeNode 12 85 12 [3,4,9,11,1,0,5,10,0,6,2] [] [] t157013 = true := by
  decide +kernel
def t157012 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157012_ok : checkTreeNode 12 85 12 [3,4,9,0,1,0,5,10,0,6,2] [11] [] t157012 = true := by
  decide +kernel
def t157011 : CertTree := (.branch false t185854 [(3,t185855),(5,t185856),(8,t185857)])
theorem t157011_ok : checkTreeNode 12 85 12 [3,4,9,0,1,0,5,6,0,8,2] [] [] t157011 = true := by
  dsimp only [t157011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185854_ok,t185855_ok,t185856_ok,t185857_ok]
  decide +kernel
def t157010 : CertTree := (.branch false t185850 [(3,t185851),(5,t185852),(7,t185853)])
theorem t157010_ok : checkTreeNode 12 85 12 [3,4,6,0,1,0,5,0,8,9,2] [] [] t157010 = true := by
  dsimp only [t157010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185850_ok,t185851_ok,t185852_ok,t185853_ok]
  decide +kernel
def t117075 : CertTree := (.dual 10001 [(392,p 0x992628f2c518828c2),(588,p 0x890628d2c518828c2),(393,p 0x88e628b1c318818c2)] [])
theorem t117075_ok : checkTreeNode 12 85 11 [3,4,0,0,1,0,9,5,10,6,2] [] [] t117075 = true := by
  decide +kernel
def t117074 : CertTree := (.advance 4 6 t157044)
theorem t117074_ok : checkTreeNode 12 85 11 [3,4,0,0,1,10,9,5,0,6,2] [] [] t117074 = true := by
  dsimp only [t117074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157044_ok]
  decide +kernel
def t117073 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2),(1,p 0x318c)] [])
theorem t117073_ok : checkTreeNode 12 85 11 [3,4,0,10,1,0,9,5,0,6,2] [] [] t117073 = true := by
  decide +kernel
def t117072 : CertTree := (.conflictDup 1 3 6 8)
theorem t117072_ok : checkTreeNode 12 85 11 [3,4,10,0,1,0,9,5,0,6,2] [] [] t117072 = true := by
  decide +kernel
def t117071 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117071_ok : checkTreeNode 12 85 11 [3,4,0,0,1,0,9,5,0,6,2] [10] [] t117071 = true := by
  decide +kernel
def t117070 : CertTree := (.branch false t157039 [(2,t157040),(3,t157041),(6,t157042),(8,t157043)])
theorem t117070_ok : checkTreeNode 12 85 11 [3,4,0,0,1,9,0,5,0,6,2] [] [] t117070 = true := by
  dsimp only [t117070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157039_ok,t157040_ok,t157041_ok,t157042_ok,t157043_ok]
  decide +kernel
def t117069 : CertTree := (.branch false t157034 [(2,t157035),(5,t157036),(6,t157037),(8,t157038)])
theorem t117069_ok : checkTreeNode 12 85 11 [3,4,0,9,1,0,0,5,0,6,2] [] [] t117069 = true := by
  dsimp only [t117069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157034_ok,t157035_ok,t157036_ok,t157037_ok,t157038_ok]
  decide +kernel
def t117068 : CertTree := (.conflictDup 0 3 8 10)
theorem t117068_ok : checkTreeNode 12 85 11 [3,4,9,0,1,0,0,5,10,6,2] [] [] t117068 = true := by
  decide +kernel
def t117067 : CertTree := (.branch false t157030 [(3,t157031),(5,t157032),(8,t157033)])
theorem t117067_ok : checkTreeNode 12 85 11 [3,4,9,0,1,0,10,5,0,6,2] [] [] t117067 = true := by
  dsimp only [t117067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157030_ok,t157031_ok,t157032_ok,t157033_ok]
  decide +kernel
def t117066 : CertTree := (.advance 4 6 t157029)
theorem t117066_ok : checkTreeNode 12 85 11 [3,4,9,0,1,10,0,5,0,6,2] [] [] t117066 = true := by
  dsimp only [t117066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157029_ok]
  decide +kernel
def t117065 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t117065_ok : checkTreeNode 12 85 11 [3,4,9,10,1,0,0,5,0,6,2] [] [] t117065 = true := by
  decide +kernel
def t117064 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t117064_ok : checkTreeNode 12 85 11 [3,4,9,0,1,0,0,5,0,6,2] [10] [] t117064 = true := by
  decide +kernel
def t117063 : CertTree := (.advance 7 9 t157028)
theorem t117063_ok : checkTreeNode 12 85 11 [3,4,0,0,1,8,0,5,6,10,2] [] [] t117063 = true := by
  dsimp only [t117063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157028_ok]
  decide +kernel
def t117062 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t117062_ok : checkTreeNode 12 85 11 [3,4,0,0,1,8,10,5,6,0,2] [] [] t117062 = true := by
  decide +kernel
def t117061 : CertTree := (.conflictDup 3 5 7 9)
theorem t117061_ok : checkTreeNode 12 85 11 [3,4,0,10,1,8,0,5,6,0,2] [] [] t117061 = true := by
  decide +kernel
def t117060 : CertTree := (.dual 33 [(1,p 0xb96a48b520b92730939478c41862083102),(1,p 0xb96a48b520b92730939468c41852082902),(1,p 0xb96a48b520a92730939468c41852082902)] [])
theorem t117060_ok : checkTreeNode 12 85 11 [3,4,10,0,1,8,0,5,6,0,2] [] [] t117060 = true := by
  decide +kernel
def t117059 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t117059_ok : checkTreeNode 12 85 11 [3,4,0,0,1,8,0,5,6,0,2] [10] [] t117059 = true := by
  decide +kernel
def t117058 : CertTree := (.advance 6 8 t157027)
theorem t117058_ok : checkTreeNode 12 85 11 [3,4,9,0,1,0,6,5,0,8,2] [] [] t117058 = true := by
  dsimp only [t117058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157027_ok]
  decide +kernel
def t117057 : CertTree := (.conflictDup 6 8 8 10)
theorem t117057_ok : checkTreeNode 12 85 11 [3,4,0,0,1,0,5,10,9,6,2] [] [] t117057 = true := by
  decide +kernel
def t117056 : CertTree := (.conflictDup 5 7 8 10)
theorem t117056_ok : checkTreeNode 12 85 11 [3,4,0,0,1,10,5,0,9,6,2] [] [] t117056 = true := by
  decide +kernel
def t117055 : CertTree := (.advance 3 5 t157026)
theorem t117055_ok : checkTreeNode 12 85 11 [3,4,0,10,1,0,5,0,9,6,2] [] [] t117055 = true := by
  dsimp only [t117055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157026_ok]
  decide +kernel
def t117054 : CertTree := (.conflictDup 0 3 8 11)
theorem t117054_ok : checkTreeNode 12 85 11 [3,4,10,0,1,0,5,0,9,6,2] [] [] t117054 = true := by
  decide +kernel
def t117053 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t117053_ok : checkTreeNode 12 85 11 [3,4,0,0,1,0,5,0,9,6,2] [10] [] t117053 = true := by
  decide +kernel
def t117052 : CertTree := (.branch false t157022 [(2,t157023),(3,t157024),(5,t157025)])
theorem t117052_ok : checkTreeNode 12 85 11 [3,4,0,0,1,0,5,9,10,6,2] [] [] t117052 = true := by
  dsimp only [t117052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157022_ok,t157023_ok,t157024_ok,t157025_ok]
  decide +kernel
def t117051 : CertTree := (.advance 4 6 t157021)
theorem t117051_ok : checkTreeNode 12 85 11 [3,4,0,0,1,10,5,9,0,6,2] [] [] t117051 = true := by
  dsimp only [t117051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157021_ok]
  decide +kernel
def t117050 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2),(1,p 0x318c)] [])
theorem t117050_ok : checkTreeNode 12 85 11 [3,4,0,10,1,0,5,9,0,6,2] [] [] t117050 = true := by
  decide +kernel
def t117049 : CertTree := (.conflictDup 1 3 6 8)
theorem t117049_ok : checkTreeNode 12 85 11 [3,4,10,0,1,0,5,9,0,6,2] [] [] t117049 = true := by
  decide +kernel
def t117048 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117048_ok : checkTreeNode 12 85 11 [3,4,0,0,1,0,5,9,0,6,2] [10] [] t117048 = true := by
  decide +kernel
def t117047 : CertTree := (.branch false t157016 [(2,t157017),(5,t157018),(7,t157019),(8,t157020)])
theorem t117047_ok : checkTreeNode 12 85 11 [3,4,0,9,1,0,5,0,0,6,2] [] [] t117047 = true := by
  dsimp only [t117047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157016_ok,t157017_ok,t157018_ok,t157019_ok,t157020_ok]
  decide +kernel
def t117046 : CertTree := (.conflictDup 0 3 8 10)
theorem t117046_ok : checkTreeNode 12 85 11 [3,4,9,0,1,0,5,0,10,6,2] [] [] t117046 = true := by
  decide +kernel
def t117045 : CertTree := (.branch false t157012 [(3,t157013),(5,t157014),(8,t157015)])
theorem t117045_ok : checkTreeNode 12 85 11 [3,4,9,0,1,0,5,10,0,6,2] [] [] t117045 = true := by
  dsimp only [t117045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157012_ok,t157013_ok,t157014_ok,t157015_ok]
  decide +kernel
def t117044 : CertTree := (.conflictDup 0 3 4 7)
theorem t117044_ok : checkTreeNode 12 85 11 [3,4,9,0,1,10,5,0,0,6,2] [] [] t117044 = true := by
  decide +kernel
def t117043 : CertTree := (.dual 33 [(1,p 0x175ca41c89062873103186),(1,p 0xbae4a0e4473143988),(2,p 0xbae4a0e4473143188),(1,p 0xba6420e3c73143188)] [])
theorem t117043_ok : checkTreeNode 12 85 11 [3,4,9,10,1,0,5,0,0,6,2] [] [] t117043 = true := by
  decide +kernel
def t117042 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t117042_ok : checkTreeNode 12 85 11 [3,4,9,0,1,0,5,0,0,6,2] [10] [] t117042 = true := by
  decide +kernel
def t117041 : CertTree := (.advance 6 8 t157011)
theorem t117041_ok : checkTreeNode 12 85 11 [3,4,9,0,1,0,5,6,0,8,2] [] [] t117041 = true := by
  dsimp only [t117041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157011_ok]
  decide +kernel
def t117040 : CertTree := (.advance 9 11 t157010)
theorem t117040_ok : checkTreeNode 12 85 11 [3,4,6,0,1,0,5,0,8,9,2] [] [] t117040 = true := by
  dsimp only [t117040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157010_ok]
  decide +kernel
def t78099 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] [])
theorem t78099_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,0,5,9,6,2] [] [] t78099 = true := by
  decide +kernel
def t78098 : CertTree := (.branch false t117071 [(2,t117072),(3,t117073),(5,t117074),(8,t117075)])
theorem t78098_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,9,5,0,6,2] [] [] t78098 = true := by
  dsimp only [t78098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117071_ok,t117072_ok,t117073_ok,t117074_ok,t117075_ok]
  decide +kernel
def t78097 : CertTree := (.advance 4 6 t117070)
theorem t78097_ok : checkTreeNode 12 85 10 [3,4,0,0,1,9,0,5,0,6,2] [] [] t78097 = true := by
  dsimp only [t78097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117070_ok]
  decide +kernel
def t78096 : CertTree := (.advance 3 5 t117069)
theorem t78096_ok : checkTreeNode 12 85 10 [3,4,0,9,1,0,0,5,0,6,2] [] [] t78096 = true := by
  dsimp only [t78096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117069_ok]
  decide +kernel
def t78095 : CertTree := (.branch false t117064 [(3,t117065),(5,t117066),(6,t117067),(8,t117068)])
theorem t78095_ok : checkTreeNode 12 85 10 [3,4,9,0,1,0,0,5,0,6,2] [] [] t78095 = true := by
  dsimp only [t78095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117064_ok,t117065_ok,t117066_ok,t117067_ok,t117068_ok]
  decide +kernel
def t78094 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t78094_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,0,5,0,6,2] [9] [] t78094 = true := by
  decide +kernel
def t78093 : CertTree := (.branch false t117059 [(2,t117060),(3,t117061),(6,t117062),(9,t117063)])
theorem t78093_ok : checkTreeNode 12 85 10 [3,4,0,0,1,8,0,5,6,0,2] [] [] t78093 = true := by
  dsimp only [t78093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117059_ok,t117060_ok,t117061_ok,t117062_ok,t117063_ok]
  decide +kernel
def t78092 : CertTree := (.dual 10000 [(625,p 0x890628f2c518828c2),(1250,p 0x78c628b1c318818c2),(208,p 0x68c628b1c318818c2),(417,p 0x3463142908)] [])
theorem t78092_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,6,5,9,8,2] [] [] t78092 = true := by
  decide +kernel
def t78091 : CertTree := (.conflictDup 4 6 9 11)
theorem t78091_ok : checkTreeNode 12 85 10 [3,4,0,0,1,9,6,5,0,8,2] [] [] t78091 = true := by
  decide +kernel
def t78090 : CertTree := (.conflictDup 3 5 9 11)
theorem t78090_ok : checkTreeNode 12 85 10 [3,4,0,9,1,0,6,5,0,8,2] [] [] t78090 = true := by
  decide +kernel
def t78089 : CertTree := (.advance 9 11 t117058)
theorem t78089_ok : checkTreeNode 12 85 10 [3,4,9,0,1,0,6,5,0,8,2] [] [] t78089 = true := by
  dsimp only [t78089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117058_ok]
  decide +kernel
def t78088 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78088_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,6,5,0,8,2] [9] [] t78088 = true := by
  decide +kernel
def t78087 : CertTree := (.branch false t117053 [(2,t117054),(3,t117055),(5,t117056),(7,t117057)])
theorem t78087_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,5,0,9,6,2] [] [] t78087 = true := by
  dsimp only [t78087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117053_ok,t117054_ok,t117055_ok,t117056_ok,t117057_ok]
  decide +kernel
def t78086 : CertTree := (.branch false t117048 [(2,t117049),(3,t117050),(5,t117051),(8,t117052)])
theorem t78086_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,5,9,0,6,2] [] [] t78086 = true := by
  dsimp only [t78086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117048_ok,t117049_ok,t117050_ok,t117051_ok,t117052_ok]
  decide +kernel
def t78085 : CertTree := (.dual 9994 [(169,p 0xbae5a0e2d061682913c718830c2),(170,p 0xbae5a0e29061482913c718830c2),(169,p 0xbae5a0e29061482913c618830c2),(1017,p 0x2e890838b1c318818c2)] [])
theorem t78085_ok : checkTreeNode 12 85 10 [3,4,0,0,1,9,5,0,0,6,2] [] [] t78085 = true := by
  decide +kernel
def t78084 : CertTree := (.advance 3 5 t117047)
theorem t78084_ok : checkTreeNode 12 85 10 [3,4,0,9,1,0,5,0,0,6,2] [] [] t78084 = true := by
  dsimp only [t78084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117047_ok]
  decide +kernel
def t78083 : CertTree := (.branch false t117042 [(3,t117043),(5,t117044),(7,t117045),(8,t117046)])
theorem t78083_ok : checkTreeNode 12 85 10 [3,4,9,0,1,0,5,0,0,6,2] [] [] t78083 = true := by
  dsimp only [t78083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117042_ok,t117043_ok,t117044_ok,t117045_ok,t117046_ok]
  decide +kernel
def t78082 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t78082_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,5,0,0,6,2] [9] [] t78082 = true := by
  decide +kernel
def t78081 : CertTree := (.conflictDup 6 8 8 10)
theorem t78081_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,5,9,6,8,2] [] [] t78081 = true := by
  decide +kernel
def t78080 : CertTree := (.conflictDup 4 6 9 11)
theorem t78080_ok : checkTreeNode 12 85 10 [3,4,0,0,1,9,5,0,6,8,2] [] [] t78080 = true := by
  decide +kernel
def t78079 : CertTree := (.conflictDup 3 5 9 11)
theorem t78079_ok : checkTreeNode 12 85 10 [3,4,0,9,1,0,5,0,6,8,2] [] [] t78079 = true := by
  decide +kernel
def t78078 : CertTree := (.conflictDup 0 3 8 11)
theorem t78078_ok : checkTreeNode 12 85 10 [3,4,9,0,1,0,5,0,6,8,2] [] [] t78078 = true := by
  decide +kernel
def t78077 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t78077_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,5,0,6,8,2] [9] [] t78077 = true := by
  decide +kernel
def t78076 : CertTree := (.conflictDup 0 3 8 10)
theorem t78076_ok : checkTreeNode 12 85 10 [3,4,8,0,1,0,5,0,6,9,2] [] [] t78076 = true := by
  decide +kernel
def t78075 : CertTree := (.conflictDup 0 3 7 9)
theorem t78075_ok : checkTreeNode 12 85 10 [3,4,8,0,1,0,5,9,6,0,2] [] [] t78075 = true := by
  decide +kernel
def t78074 : CertTree := (.conflictDup 0 3 4 7)
theorem t78074_ok : checkTreeNode 12 85 10 [3,4,8,0,1,9,5,0,6,0,2] [] [] t78074 = true := by
  decide +kernel
def t78073 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t78073_ok : checkTreeNode 12 85 10 [3,4,8,9,1,0,5,0,6,0,2] [] [] t78073 = true := by
  decide +kernel
def t78072 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t78072_ok : checkTreeNode 12 85 10 [3,4,8,0,1,0,5,0,6,0,2] [9] [] t78072 = true := by
  decide +kernel
def t78071 : CertTree := (.dual 10 [(1,p 0x992628f2c518828c2)] [])
theorem t78071_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,5,6,9,8,2] [] [] t78071 = true := by
  decide +kernel
def t78070 : CertTree := (.conflictDup 4 6 9 11)
theorem t78070_ok : checkTreeNode 12 85 10 [3,4,0,0,1,9,5,6,0,8,2] [] [] t78070 = true := by
  decide +kernel
def t78069 : CertTree := (.conflictDup 3 5 9 11)
theorem t78069_ok : checkTreeNode 12 85 10 [3,4,0,9,1,0,5,6,0,8,2] [] [] t78069 = true := by
  decide +kernel
def t78068 : CertTree := (.advance 9 11 t117041)
theorem t78068_ok : checkTreeNode 12 85 10 [3,4,9,0,1,0,5,6,0,8,2] [] [] t78068 = true := by
  dsimp only [t78068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117041_ok]
  decide +kernel
def t78067 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78067_ok : checkTreeNode 12 85 10 [3,4,0,0,1,0,5,6,0,8,2] [9] [] t78067 = true := by
  decide +kernel
def t78066 : CertTree := (.advance 1 3 t117040)
theorem t78066_ok : checkTreeNode 12 85 10 [3,4,6,0,1,0,5,0,8,9,2] [] [] t78066 = true := by
  dsimp only [t78066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117040_ok]
  decide +kernel
def t78065 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931468a41852082902)] [])
theorem t78065_ok : checkTreeNode 12 85 10 [3,4,6,0,1,0,5,9,8,0,2] [] [] t78065 = true := by
  decide +kernel
def t78064 : CertTree := (.conflictDup 1 3 4 6)
theorem t78064_ok : checkTreeNode 12 85 10 [3,4,6,0,1,9,5,0,8,0,2] [] [] t78064 = true := by
  decide +kernel
def t78063 : CertTree := (.conflictDup 1 3 3 5)
theorem t78063_ok : checkTreeNode 12 85 10 [3,4,6,9,1,0,5,0,8,0,2] [] [] t78063 = true := by
  decide +kernel
def t78062 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t78062_ok : checkTreeNode 12 85 10 [3,4,6,0,1,0,5,0,8,0,2] [9] [] t78062 = true := by
  decide +kernel
def t42402 : CertTree := (.branch false t78094 [(2,t78095),(3,t78096),(5,t78097),(6,t78098),(8,t78099)])
theorem t42402_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,0,5,0,6,2] [] [] t42402 = true := by
  dsimp only [t42402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78094_ok,t78095_ok,t78096_ok,t78097_ok,t78098_ok,t78099_ok]
  decide +kernel
def t42401 : CertTree := (.dual 20 [(1,p 0x2e992628f2c518828c2),(3,p 0x2268c628b1c318818c2),(2,p 0x3cd18c51618c6)] [])
theorem t42401_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,0,5,6,8,2] [] [] t42401 = true := by
  decide +kernel
def t42400 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c992628f34518828c2),(561,p 0x172d4916a40b51c990628f34518828c2),(94,p 0x172d4916a40b51c990628f2c518828c2),(327,p 0x5cb52478e628b1c318818c2),(514,p 0x5cb52468c628b1c318818c2),(93,p 0xb96a48d18c51618c6),(94,p 0x2e5292)] [])
theorem t42400_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,8,5,6,0,2] [] [] t42400 = true := by
  decide +kernel
def t42399 : CertTree := (.advance 4 6 t78093)
theorem t42399_ok : checkTreeNode 12 85 9 [3,4,0,0,1,8,0,5,6,0,2] [] [] t42399 = true := by
  dsimp only [t42399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78093_ok]
  decide +kernel
def t42398 : CertTree := (.dual 9999 [(833,p 0x172d4916a41544831439882c518828c2),(278,p 0x172d4916a41344731431882c518828c2),(833,p 0x5ca52479a318a)] [])
theorem t42398_ok : checkTreeNode 12 85 9 [3,4,0,8,1,0,0,5,6,0,2] [] [] t42398 = true := by
  decide +kernel
def t42397 : CertTree := (.dual 10000 [(263,p 0x172d4916a4174c931468c41852082902),(263,p 0x172d4916a4134c931468c41852082902),(263,p 0x172d4916a4134c931468a41852082902),(1185,p 0xb96a4913463142908)] [])
theorem t42397_ok : checkTreeNode 12 85 9 [3,4,8,0,1,0,0,5,6,0,2] [] [] t42397 = true := by
  decide +kernel
def t42396 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t42396_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,0,5,6,0,2] [8] [] t42396 = true := by
  decide +kernel
def t42395 : CertTree := (.branch false t78088 [(2,t78089),(3,t78090),(5,t78091),(8,t78092)])
theorem t42395_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,6,5,0,8,2] [] [] t42395 = true := by
  dsimp only [t42395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78088_ok,t78089_ok,t78090_ok,t78091_ok,t78092_ok]
  decide +kernel
def t42394 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c992628f34518828c2),(561,p 0x172d4916a40b51c990628f34518828c2),(94,p 0x172d4916a40b51c990628f2c518828c2),(327,p 0x5cb52478e628b1c318818c2),(514,p 0x5cb52468c628b1c318818c2),(93,p 0xb96a48d18c51618c6),(94,p 0x2e5292)] [])
theorem t42394_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,6,5,8,0,2] [] [] t42394 = true := by
  decide +kernel
def t42393 : CertTree := (.dual 10003 [(175,p 0x175cb4a05a4e2d261692913c618830c2),(527,p 0x175cb4a05a4e252612929134618830c2),(1403,p 0x5c94a418c6),(176,p 0x2a4a52)] [])
theorem t42393_ok : checkTreeNode 12 85 9 [3,4,0,0,1,8,6,5,0,0,2] [] [] t42393 = true := by
  decide +kernel
def t42392 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t42392_ok : checkTreeNode 12 85 9 [3,4,0,8,1,0,6,5,0,0,2] [] [] t42392 = true := by
  decide +kernel
def t42391 : CertTree := (.dual 10002 [(645,p 0x175cb4a05a4e4c831478c41852082902),(323,p 0x175cb4a05a4e44831468a41852082902),(645,p 0x1725291a318a),(968,p 0x5294)] [])
theorem t42391_ok : checkTreeNode 12 85 9 [3,4,8,0,1,0,6,5,0,0,2] [] [] t42391 = true := by
  decide +kernel
def t42390 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t42390_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,6,5,0,0,2] [8] [] t42390 = true := by
  decide +kernel
def t42389 : CertTree := (.branch false t78082 [(2,t78083),(3,t78084),(5,t78085),(7,t78086),(8,t78087)])
theorem t42389_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,5,0,0,6,2] [] [] t42389 = true := by
  dsimp only [t42389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78082_ok,t78083_ok,t78084_ok,t78085_ok,t78086_ok,t78087_ok]
  decide +kernel
def t42388 : CertTree := (.branch false t78077 [(2,t78078),(3,t78079),(5,t78080),(7,t78081)])
theorem t42388_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,5,0,6,8,2] [] [] t42388 = true := by
  dsimp only [t42388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78077_ok,t78078_ok,t78079_ok,t78080_ok,t78081_ok]
  decide +kernel
def t42387 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c992628f34518828c2),(561,p 0x172d4916a40b51c990628f34518828c2),(94,p 0x172d4916a40b51c990628f2c518828c2),(327,p 0x5cb52478e628b1c318818c2),(514,p 0x5cb52468c628b1c318818c2),(93,p 0xb96a48d18c51618c6),(94,p 0x2e5292)] [])
theorem t42387_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,5,8,6,0,2] [] [] t42387 = true := by
  decide +kernel
def t42386 : CertTree := (.dual 10006 [(455,p 0x172d492e5a0e2d061282913c718830c2),(909,p 0x5cb524990838b1c318818c2),(454,p 0xb96a48842058e18c4)] [])
theorem t42386_ok : checkTreeNode 12 85 9 [3,4,0,0,1,8,5,0,6,0,2] [] [] t42386 = true := by
  decide +kernel
def t42385 : CertTree := (.dual 20 [(1,p 0x172d492e5a0e4c9314398834618828c2),(1,p 0x172d492e4a0e44831439882c518828c2),(6,p 0x5294)] [])
theorem t42385_ok : checkTreeNode 12 85 9 [3,4,0,8,1,0,5,0,6,0,2] [] [] t42385 = true := by
  decide +kernel
def t42384 : CertTree := (.branch false t78072 [(3,t78073),(5,t78074),(7,t78075),(9,t78076)])
theorem t42384_ok : checkTreeNode 12 85 9 [3,4,8,0,1,0,5,0,6,0,2] [] [] t42384 = true := by
  dsimp only [t42384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78072_ok,t78073_ok,t78074_ok,t78075_ok,t78076_ok]
  decide +kernel
def t42383 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t42383_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,5,0,6,0,2] [8] [] t42383 = true := by
  decide +kernel
def t42382 : CertTree := (.branch false t78067 [(2,t78068),(3,t78069),(5,t78070),(8,t78071)])
theorem t42382_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,5,6,0,8,2] [] [] t42382 = true := by
  dsimp only [t42382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78067_ok,t78068_ok,t78069_ok,t78070_ok,t78071_ok]
  decide +kernel
def t42381 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c992628f34518828c2),(561,p 0x172d4916a40b51c990628f34518828c2),(94,p 0x172d4916a40b51c990628f2c518828c2),(327,p 0x5cb52478e628b1c318818c2),(514,p 0x5cb52468c628b1c318818c2),(93,p 0xb96a48d18c51618c6),(94,p 0x2e5292)] [])
theorem t42381_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,5,6,8,0,2] [] [] t42381 = true := by
  decide +kernel
def t42380 : CertTree := (.dual 10003 [(175,p 0x175cb4a05a4e2d261692913c618830c2),(527,p 0x175cb4a05a4e252612929134618830c2),(1403,p 0x5c94a418c6),(176,p 0x2a4a52)] [])
theorem t42380_ok : checkTreeNode 12 85 9 [3,4,0,0,1,8,5,6,0,0,2] [] [] t42380 = true := by
  decide +kernel
def t42379 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t42379_ok : checkTreeNode 12 85 9 [3,4,0,8,1,0,5,6,0,0,2] [] [] t42379 = true := by
  decide +kernel
def t42378 : CertTree := (.dual 10002 [(645,p 0x175cb4a05a4e4c831478c41852082902),(323,p 0x175cb4a05a4e44831468a41852082902),(645,p 0x1725291a318a),(968,p 0x5294)] [])
theorem t42378_ok : checkTreeNode 12 85 9 [3,4,8,0,1,0,5,6,0,0,2] [] [] t42378 = true := by
  decide +kernel
def t42377 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t42377_ok : checkTreeNode 12 85 9 [3,4,0,0,1,0,5,6,0,0,2] [8] [] t42377 = true := by
  decide +kernel
def t42376 : CertTree := (.conflictDup 1 3 9 11)
theorem t42376_ok : checkTreeNode 12 85 9 [3,4,6,0,1,0,5,0,0,8,2] [] [] t42376 = true := by
  decide +kernel
def t42375 : CertTree := (.branch false t78062 [(3,t78063),(5,t78064),(7,t78065),(9,t78066)])
theorem t42375_ok : checkTreeNode 12 85 9 [3,4,6,0,1,0,5,0,8,0,2] [] [] t42375 = true := by
  dsimp only [t42375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78062_ok,t78063_ok,t78064_ok,t78065_ok,t78066_ok]
  decide +kernel
def t42374 : CertTree := (.conflictDup 0 3 6 8)
theorem t42374_ok : checkTreeNode 12 85 9 [3,4,6,0,1,0,5,8,0,0,2] [] [] t42374 = true := by
  decide +kernel
def t42373 : CertTree := (.conflictDup 0 3 5 7)
theorem t42373_ok : checkTreeNode 12 85 9 [3,4,6,0,1,8,5,0,0,0,2] [] [] t42373 = true := by
  decide +kernel
def t42372 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t42372_ok : checkTreeNode 12 85 9 [3,4,6,8,1,0,5,0,0,0,2] [] [] t42372 = true := by
  decide +kernel
def t42371 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t42371_ok : checkTreeNode 12 85 9 [3,4,6,0,1,0,5,0,0,0,2] [8] [] t42371 = true := by
  decide +kernel
def t21154 : CertTree := (.advance 9 11 t42402)
theorem t21154_ok : checkTreeNode 12 85 8 [3,4,0,0,1,0,0,5,0,6,2] [] [] t21154 = true := by
  dsimp only [t21154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42402_ok]
  decide +kernel
def t21153 : CertTree := (.branch false t42396 [(2,t42397),(3,t42398),(5,t42399),(6,t42400),(9,t42401)])
theorem t21153_ok : checkTreeNode 12 85 8 [3,4,0,0,1,0,0,5,6,0,2] [] [] t21153 = true := by
  dsimp only [t21153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42396_ok,t42397_ok,t42398_ok,t42399_ok,t42400_ok,t42401_ok]
  decide +kernel
def t21152 : CertTree := (.branch false t42390 [(2,t42391),(3,t42392),(5,t42393),(8,t42394),(9,t42395)])
theorem t21152_ok : checkTreeNode 12 85 8 [3,4,0,0,1,0,6,5,0,0,2] [] [] t21152 = true := by
  dsimp only [t21152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42390_ok,t42391_ok,t42392_ok,t42393_ok,t42394_ok,t42395_ok]
  decide +kernel
def t21151 : CertTree := (.advance 9 11 t42389)
theorem t21151_ok : checkTreeNode 12 85 8 [3,4,0,0,1,0,5,0,0,6,2] [] [] t21151 = true := by
  dsimp only [t21151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42389_ok]
  decide +kernel
def t21150 : CertTree := (.branch false t42383 [(2,t42384),(3,t42385),(5,t42386),(7,t42387),(9,t42388)])
theorem t21150_ok : checkTreeNode 12 85 8 [3,4,0,0,1,0,5,0,6,0,2] [] [] t21150 = true := by
  dsimp only [t21150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42383_ok,t42384_ok,t42385_ok,t42386_ok,t42387_ok,t42388_ok]
  decide +kernel
def t21149 : CertTree := (.branch false t42377 [(2,t42378),(3,t42379),(5,t42380),(8,t42381),(9,t42382)])
theorem t21149_ok : checkTreeNode 12 85 8 [3,4,0,0,1,0,5,6,0,0,2] [] [] t21149 = true := by
  dsimp only [t21149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42377_ok,t42378_ok,t42379_ok,t42380_ok,t42381_ok,t42382_ok]
  decide +kernel
def t21148 : CertTree := (.branch false t42371 [(3,t42372),(5,t42373),(7,t42374),(8,t42375),(9,t42376)])
theorem t21148_ok : checkTreeNode 12 85 8 [3,4,6,0,1,0,5,0,0,0,2] [] [] t21148 = true := by
  dsimp only [t21148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42371_ok,t42372_ok,t42373_ok,t42374_ok,t42375_ok,t42376_ok]
  decide +kernel
def t10060 : CertTree := (.advance 0 2 t21154)
theorem t10060_ok : checkTreeNode 12 85 7 [3,4,0,0,1,0,0,5,0,6,2] [] [] t10060 = true := by
  dsimp only [t10060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21154_ok]
  decide +kernel
def t10059 : CertTree := (.advance 0 2 t21153)
theorem t10059_ok : checkTreeNode 12 85 7 [3,4,0,0,1,0,0,5,6,0,2] [] [] t10059 = true := by
  dsimp only [t10059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21153_ok]
  decide +kernel
def t10058 : CertTree := (.advance 0 2 t21152)
theorem t10058_ok : checkTreeNode 12 85 7 [3,4,0,0,1,0,6,5,0,0,2] [] [] t10058 = true := by
  dsimp only [t10058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21152_ok]
  decide +kernel
def t10057 : CertTree := (.conflictDup 0 2 4 6)
theorem t10057_ok : checkTreeNode 12 85 7 [3,4,0,0,1,6,0,5,0,0,2] [] [] t10057 = true := by
  decide +kernel
def t10056 : CertTree := (.conflictDup 0 2 3 5)
theorem t10056_ok : checkTreeNode 12 85 7 [3,4,0,6,1,0,0,5,0,0,2] [] [] t10056 = true := by
  decide +kernel
def t10055 : CertTree := (.dual 9 [(1,p 0x2eb96941544831468a41852082902),(1,p 0x5c94a479a318a)] [])
theorem t10055_ok : checkTreeNode 12 85 7 [3,4,6,0,1,0,0,5,0,0,2] [] [] t10055 = true := by
  decide +kernel
def t10054 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t10054_ok : checkTreeNode 12 85 7 [3,4,0,0,1,0,0,5,0,0,2] [6] [] t10054 = true := by
  decide +kernel
def t10053 : CertTree := (.advance 0 2 t21151)
theorem t10053_ok : checkTreeNode 12 85 7 [3,4,0,0,1,0,5,0,0,6,2] [] [] t10053 = true := by
  dsimp only [t10053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21151_ok]
  decide +kernel
def t10052 : CertTree := (.advance 0 2 t21150)
theorem t10052_ok : checkTreeNode 12 85 7 [3,4,0,0,1,0,5,0,6,0,2] [] [] t10052 = true := by
  dsimp only [t10052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21150_ok]
  decide +kernel
def t10051 : CertTree := (.advance 0 2 t21149)
theorem t10051_ok : checkTreeNode 12 85 7 [3,4,0,0,1,0,5,6,0,0,2] [] [] t10051 = true := by
  dsimp only [t10051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21149_ok]
  decide +kernel
def t10050 : CertTree := (.conflictDup 0 2 4 6)
theorem t10050_ok : checkTreeNode 12 85 7 [3,4,0,0,1,6,5,0,0,0,2] [] [] t10050 = true := by
  decide +kernel
def t10049 : CertTree := (.conflictDup 0 2 3 5)
theorem t10049_ok : checkTreeNode 12 85 7 [3,4,0,6,1,0,5,0,0,0,2] [] [] t10049 = true := by
  decide +kernel
def t10048 : CertTree := (.advance 0 2 t21148)
theorem t10048_ok : checkTreeNode 12 85 7 [3,4,6,0,1,0,5,0,0,0,2] [] [] t10048 = true := by
  dsimp only [t10048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21148_ok]
  decide +kernel
def t10047 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t10047_ok : checkTreeNode 12 85 7 [3,4,0,0,1,0,5,0,0,0,2] [6] [] t10047 = true := by
  decide +kernel
def t4059 : CertTree := (.branch false t10054 [(2,t10055),(3,t10056),(5,t10057),(6,t10058),(8,t10059),(9,t10060)])
theorem t4059_ok : checkTreeNode 12 85 6 [3,4,0,0,1,0,0,5,0,0,2] [] [] t4059 = true := by
  dsimp only [t4059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10054_ok,t10055_ok,t10056_ok,t10057_ok,t10058_ok,t10059_ok,t10060_ok]
  decide +kernel
def t4058 : CertTree := (.branch false t10047 [(2,t10048),(3,t10049),(5,t10050),(7,t10051),(8,t10052),(9,t10053)])
theorem t4058_ok : checkTreeNode 12 85 6 [3,4,0,0,1,0,5,0,0,0,2] [] [] t4058 = true := by
  dsimp only [t4058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10047_ok,t10048_ok,t10049_ok,t10050_ok,t10051_ok,t10052_ok,t10053_ok]
  decide +kernel
end Pure12L85
