import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210828 : CertTree := (.conflictDup 3 6 8 11)
theorem t210828_ok : checkTreeNode 12 85 17 [2,1,11,10,8,7,13,6,16,5,4] [] [] t210828 = true := by
  decide +kernel
def t210827 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210827_ok : checkTreeNode 12 85 17 [2,1,11,10,8,7,13,6,0,5,4] [16] [] t210827 = true := by
  decide +kernel
def t209967 : CertTree := (.branch false t210827 [(8,t210828)])
theorem t209967_ok : checkTreeNode 12 85 16 [2,1,11,10,8,7,13,6,0,5,4] [] [] t209967 = true := by
  dsimp only [t209967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210827_ok,t210828_ok]
  decide +kernel
def t207115 : CertTree := (.advance 4 6 t209967)
theorem t207115_ok : checkTreeNode 12 85 15 [2,1,11,10,8,7,13,6,0,5,4] [] [] t207115 = true := by
  dsimp only [t207115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209967_ok]
  decide +kernel
def t199037 : CertTree := (.conflictDup 1 4 8 11)
theorem t199037_ok : checkTreeNode 12 85 14 [2,1,11,10,8,7,0,6,13,5,4] [] [] t199037 = true := by
  decide +kernel
def t199036 : CertTree := (.advance 0 3 t207115)
theorem t199036_ok : checkTreeNode 12 85 14 [2,1,11,10,8,7,13,6,0,5,4] [] [] t199036 = true := by
  dsimp only [t199036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207115_ok]
  decide +kernel
def t199035 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t199035_ok : checkTreeNode 12 85 14 [2,1,11,10,8,7,0,6,0,5,4] [13] [] t199035 = true := by
  decide +kernel
def t199034 : CertTree := (.conflictDup 0 4 8 11)
theorem t199034_ok : checkTreeNode 12 85 14 [2,1,11,8,0,7,10,6,13,5,4] [] [] t199034 = true := by
  decide +kernel
def t199033 : CertTree := (.conflictDup 1 4 4 6)
theorem t199033_ok : checkTreeNode 12 85 14 [2,1,11,8,13,7,10,6,0,5,4] [] [] t199033 = true := by
  decide +kernel
def t199032 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t199032_ok : checkTreeNode 12 85 14 [2,1,11,8,0,7,10,6,0,5,4] [13] [] t199032 = true := by
  decide +kernel
def t199031 : CertTree := (.conflictDup 5 7 8 10)
theorem t199031_ok : checkTreeNode 12 85 14 [2,1,11,0,7,8,10,6,13,5,4] [] [] t199031 = true := by
  decide +kernel
def t199030 : CertTree := (.conflictDup 2 4 5 8)
theorem t199030_ok : checkTreeNode 12 85 14 [2,1,11,13,7,8,10,6,0,5,4] [] [] t199030 = true := by
  decide +kernel
def t199029 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199029_ok : checkTreeNode 12 85 14 [2,1,11,0,7,8,10,6,0,5,4] [13] [] t199029 = true := by
  decide +kernel
def t180965 : CertTree := (.conflictDup 5 7 8 10)
theorem t180965_ok : checkTreeNode 12 85 13 [2,1,0,11,8,10,7,6,12,5,4] [] [] t180965 = true := by
  decide +kernel
def t180964 : CertTree := (.conflictDup 1 3 6 8)
theorem t180964_ok : checkTreeNode 12 85 13 [2,1,12,11,8,10,7,6,0,5,4] [] [] t180964 = true := by
  decide +kernel
def t180963 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180963_ok : checkTreeNode 12 85 13 [2,1,0,11,8,10,7,6,0,5,4] [12] [] t180963 = true := by
  decide +kernel
def t180962 : CertTree := (.conflictDup 4 6 8 11)
theorem t180962_ok : checkTreeNode 12 85 13 [2,1,0,10,8,12,7,6,11,5,4] [] [] t180962 = true := by
  decide +kernel
def t180961 : CertTree := (.conflictDup 2 4 7 10)
theorem t180961_ok : checkTreeNode 12 85 13 [2,1,12,10,8,0,7,6,11,5,4] [] [] t180961 = true := by
  decide +kernel
def t180960 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180960_ok : checkTreeNode 12 85 13 [2,1,0,10,8,0,7,6,11,5,4] [12] [] t180960 = true := by
  decide +kernel
def t180959 : CertTree := (.conflictDup 4 6 8 11)
theorem t180959_ok : checkTreeNode 12 85 13 [2,1,0,8,11,10,7,6,12,5,4] [] [] t180959 = true := by
  decide +kernel
def t180958 : CertTree := (.conflictDup 1 3 6 8)
theorem t180958_ok : checkTreeNode 12 85 13 [2,1,12,8,11,10,7,6,0,5,4] [] [] t180958 = true := by
  decide +kernel
def t180957 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180957_ok : checkTreeNode 12 85 13 [2,1,0,8,11,10,7,6,0,5,4] [12] [] t180957 = true := by
  decide +kernel
def t180956 : CertTree := (.conflictDup 4 6 7 10)
theorem t180956_ok : checkTreeNode 12 85 13 [2,1,0,8,10,12,7,6,11,5,4] [] [] t180956 = true := by
  decide +kernel
def t180955 : CertTree := (.conflictDup 2 4 8 11)
theorem t180955_ok : checkTreeNode 12 85 13 [2,1,12,8,10,0,7,6,11,5,4] [] [] t180955 = true := by
  decide +kernel
def t180954 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180954_ok : checkTreeNode 12 85 13 [2,1,0,8,10,0,7,6,11,5,4] [12] [] t180954 = true := by
  decide +kernel
def t180953 : CertTree := (.conflictDup 5 7 8 10)
theorem t180953_ok : checkTreeNode 12 85 13 [2,1,0,11,8,7,10,6,12,5,4] [] [] t180953 = true := by
  decide +kernel
def t180952 : CertTree := (.conflictDup 2 4 5 8)
theorem t180952_ok : checkTreeNode 12 85 13 [2,1,12,11,8,7,10,6,0,5,4] [] [] t180952 = true := by
  decide +kernel
def t180951 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180951_ok : checkTreeNode 12 85 13 [2,1,0,11,8,7,10,6,0,5,4] [12] [] t180951 = true := by
  decide +kernel
def t180950 : CertTree := (.conflictDup 3 5 6 8)
theorem t180950_ok : checkTreeNode 12 85 13 [2,1,0,10,8,7,12,6,11,5,4] [] [] t180950 = true := by
  decide +kernel
def t180949 : CertTree := (.conflictDup 2 4 7 10)
theorem t180949_ok : checkTreeNode 12 85 13 [2,1,12,10,8,7,0,6,11,5,4] [] [] t180949 = true := by
  decide +kernel
def t180948 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180948_ok : checkTreeNode 12 85 13 [2,1,0,10,8,7,0,6,11,5,4] [12] [] t180948 = true := by
  decide +kernel
def t180947 : CertTree := (.branch false t199035 [(6,t199036),(8,t199037)])
theorem t180947_ok : checkTreeNode 12 85 13 [2,1,11,10,8,7,0,6,0,5,4] [] [] t180947 = true := by
  dsimp only [t180947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199035_ok,t199036_ok,t199037_ok]
  decide +kernel
def t180946 : CertTree := (.conflictDup 4 6 8 11)
theorem t180946_ok : checkTreeNode 12 85 13 [2,1,0,8,12,7,11,6,10,5,4] [] [] t180946 = true := by
  decide +kernel
def t180945 : CertTree := (.conflictDup 0 3 8 10)
theorem t180945_ok : checkTreeNode 12 85 13 [2,1,12,8,0,7,11,6,10,5,4] [] [] t180945 = true := by
  decide +kernel
def t180944 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180944_ok : checkTreeNode 12 85 13 [2,1,0,8,0,7,11,6,10,5,4] [12] [] t180944 = true := by
  decide +kernel
def t180943 : CertTree := (.conflictDup 5 7 8 10)
theorem t180943_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,10,6,12,5,4] [] [] t180943 = true := by
  decide +kernel
def t180942 : CertTree := (.conflictDup 0 4 5 8)
theorem t180942_ok : checkTreeNode 12 85 13 [2,1,12,8,11,7,10,6,0,5,4] [] [] t180942 = true := by
  decide +kernel
def t180941 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180941_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,10,6,0,5,4] [12] [] t180941 = true := by
  decide +kernel
def t180940 : CertTree := (.branch false t199032 [(4,t199033),(8,t199034)])
theorem t180940_ok : checkTreeNode 12 85 13 [2,1,11,8,0,7,10,6,0,5,4] [] [] t180940 = true := by
  dsimp only [t180940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199032_ok,t199033_ok,t199034_ok]
  decide +kernel
def t180939 : CertTree := (.conflictDup 4 6 8 11)
theorem t180939_ok : checkTreeNode 12 85 13 [2,1,0,11,7,12,8,6,10,5,4] [] [] t180939 = true := by
  decide +kernel
def t180938 : CertTree := (.conflictDup 0 3 8 10)
theorem t180938_ok : checkTreeNode 12 85 13 [2,1,12,11,7,0,8,6,10,5,4] [] [] t180938 = true := by
  decide +kernel
def t180937 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180937_ok : checkTreeNode 12 85 13 [2,1,0,11,7,0,8,6,10,5,4] [12] [] t180937 = true := by
  decide +kernel
def t180936 : CertTree := (.conflictDup 3 5 8 10)
theorem t180936_ok : checkTreeNode 12 85 13 [2,1,0,10,7,11,8,6,12,5,4] [] [] t180936 = true := by
  decide +kernel
def t180935 : CertTree := (.conflictDup 0 4 5 8)
theorem t180935_ok : checkTreeNode 12 85 13 [2,1,12,10,7,11,8,6,0,5,4] [] [] t180935 = true := by
  decide +kernel
def t180934 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180934_ok : checkTreeNode 12 85 13 [2,1,0,10,7,11,8,6,0,5,4] [12] [] t180934 = true := by
  decide +kernel
def t180933 : CertTree := (.branch false t199029 [(3,t199030),(8,t199031)])
theorem t180933_ok : checkTreeNode 12 85 13 [2,1,11,0,7,8,10,6,0,5,4] [] [] t180933 = true := by
  dsimp only [t180933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199029_ok,t199030_ok,t199031_ok]
  decide +kernel
def t180932 : CertTree := (.conflictDup 5 7 8 11)
theorem t180932_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,10,6,12,5,4] [] [] t180932 = true := by
  decide +kernel
def t180931 : CertTree := (.conflictDup 2 5 5 8)
theorem t180931_ok : checkTreeNode 12 85 13 [2,1,12,8,7,11,10,6,0,5,4] [] [] t180931 = true := by
  decide +kernel
def t180930 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180930_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,10,6,0,5,4] [12] [] t180930 = true := by
  decide +kernel
def t180929 : CertTree := (.conflictDup 4 6 8 11)
theorem t180929_ok : checkTreeNode 12 85 13 [2,1,0,7,10,11,8,6,12,5,4] [] [] t180929 = true := by
  decide +kernel
def t180928 : CertTree := (.conflictDup 2 4 5 7)
theorem t180928_ok : checkTreeNode 12 85 13 [2,1,12,7,10,11,8,6,0,5,4] [] [] t180928 = true := by
  decide +kernel
def t180927 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180927_ok : checkTreeNode 12 85 13 [2,1,0,7,10,11,8,6,0,5,4] [12] [] t180927 = true := by
  decide +kernel
def t180926 : CertTree := (.conflictDup 5 7 8 11)
theorem t180926_ok : checkTreeNode 12 85 13 [2,1,0,7,8,11,10,6,12,5,4] [] [] t180926 = true := by
  decide +kernel
def t180925 : CertTree := (.conflictDup 2 5 5 8)
theorem t180925_ok : checkTreeNode 12 85 13 [2,1,12,7,8,11,10,6,0,5,4] [] [] t180925 = true := by
  decide +kernel
def t180924 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180924_ok : checkTreeNode 12 85 13 [2,1,0,7,8,11,10,6,0,5,4] [12] [] t180924 = true := by
  decide +kernel
def t180923 : CertTree := (.conflictDup 5 7 7 10)
theorem t180923_ok : checkTreeNode 12 85 13 [2,1,0,7,8,10,12,6,11,5,4] [] [] t180923 = true := by
  decide +kernel
def t180922 : CertTree := (.conflictDup 1 4 8 11)
theorem t180922_ok : checkTreeNode 12 85 13 [2,1,12,7,8,10,0,6,11,5,4] [] [] t180922 = true := by
  decide +kernel
def t180921 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180921_ok : checkTreeNode 12 85 13 [2,1,0,7,8,10,0,6,11,5,4] [12] [] t180921 = true := by
  decide +kernel
def t180920 : CertTree := (.conflictDup 5 7 8 11)
theorem t180920_ok : checkTreeNode 12 85 13 [2,1,0,7,8,10,11,6,12,5,4] [] [] t180920 = true := by
  decide +kernel
def t180919 : CertTree := (.conflictDup 2 5 5 8)
theorem t180919_ok : checkTreeNode 12 85 13 [2,1,12,7,8,10,11,6,0,5,4] [] [] t180919 = true := by
  decide +kernel
def t180918 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180918_ok : checkTreeNode 12 85 13 [2,1,0,7,8,10,11,6,0,5,4] [12] [] t180918 = true := by
  decide +kernel
def t149937 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t149937_ok : checkTreeNode 12 85 12 [2,1,0,0,10,8,7,6,11,5,4] [] [] t149937 = true := by
  decide +kernel
def t149936 : CertTree := (.conflictDup 3 5 5 8)
theorem t149936_ok : checkTreeNode 12 85 12 [2,1,0,11,10,8,7,6,0,5,4] [] [] t149936 = true := by
  decide +kernel
def t149935 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t149935_ok : checkTreeNode 12 85 12 [2,1,11,0,10,8,7,6,0,5,4] [] [] t149935 = true := by
  decide +kernel
def t149934 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149934_ok : checkTreeNode 12 85 12 [2,1,0,0,10,8,7,6,0,5,4] [11] [] t149934 = true := by
  decide +kernel
def t149933 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t149933_ok : checkTreeNode 12 85 12 [2,1,0,10,0,8,7,6,11,5,4] [] [] t149933 = true := by
  decide +kernel
def t149932 : CertTree := (.conflictDup 3 5 5 8)
theorem t149932_ok : checkTreeNode 12 85 12 [2,1,0,10,11,8,7,6,0,5,4] [] [] t149932 = true := by
  decide +kernel
def t149931 : CertTree := (.conflictDup 2 4 5 8)
theorem t149931_ok : checkTreeNode 12 85 12 [2,1,11,10,0,8,7,6,0,5,4] [] [] t149931 = true := by
  decide +kernel
def t149930 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149930_ok : checkTreeNode 12 85 12 [2,1,0,10,0,8,7,6,0,5,4] [11] [] t149930 = true := by
  decide +kernel
def t149929 : CertTree := (.conflictDup 5 7 7 9)
theorem t149929_ok : checkTreeNode 12 85 12 [2,1,0,0,8,10,7,6,11,5,4] [] [] t149929 = true := by
  decide +kernel
def t149928 : CertTree := (.branch false t180963 [(2,t180964),(8,t180965)])
theorem t149928_ok : checkTreeNode 12 85 12 [2,1,0,11,8,10,7,6,0,5,4] [] [] t149928 = true := by
  dsimp only [t149928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180963_ok,t180964_ok,t180965_ok]
  decide +kernel
def t149927 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t149927_ok : checkTreeNode 12 85 12 [2,1,11,0,8,10,7,6,0,5,4] [] [] t149927 = true := by
  decide +kernel
def t149926 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149926_ok : checkTreeNode 12 85 12 [2,1,0,0,8,10,7,6,0,5,4] [11] [] t149926 = true := by
  decide +kernel
def t149925 : CertTree := (.branch false t180960 [(2,t180961),(5,t180962)])
theorem t149925_ok : checkTreeNode 12 85 12 [2,1,0,10,8,0,7,6,11,5,4] [] [] t149925 = true := by
  dsimp only [t149925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180960_ok,t180961_ok,t180962_ok]
  decide +kernel
def t149924 : CertTree := (.conflictDup 3 5 5 7)
theorem t149924_ok : checkTreeNode 12 85 12 [2,1,0,10,8,11,7,6,0,5,4] [] [] t149924 = true := by
  decide +kernel
def t149923 : CertTree := (.dual 1 [(1,p 0x94a4318c)] [])
theorem t149923_ok : checkTreeNode 12 85 12 [2,1,11,10,8,0,7,6,0,5,4] [] [] t149923 = true := by
  decide +kernel
def t149922 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149922_ok : checkTreeNode 12 85 12 [2,1,0,10,8,0,7,6,0,5,4] [11] [] t149922 = true := by
  decide +kernel
def t149921 : CertTree := (.conflictDup 5 7 7 9)
theorem t149921_ok : checkTreeNode 12 85 12 [2,1,0,8,0,10,7,6,11,5,4] [] [] t149921 = true := by
  decide +kernel
def t149920 : CertTree := (.branch false t180957 [(2,t180958),(8,t180959)])
theorem t149920_ok : checkTreeNode 12 85 12 [2,1,0,8,11,10,7,6,0,5,4] [] [] t149920 = true := by
  dsimp only [t149920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180957_ok,t180958_ok,t180959_ok]
  decide +kernel
def t149919 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t149919_ok : checkTreeNode 12 85 12 [2,1,11,8,0,10,7,6,0,5,4] [] [] t149919 = true := by
  decide +kernel
def t149918 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149918_ok : checkTreeNode 12 85 12 [2,1,0,8,0,10,7,6,0,5,4] [11] [] t149918 = true := by
  decide +kernel
def t149917 : CertTree := (.branch false t180954 [(2,t180955),(5,t180956)])
theorem t149917_ok : checkTreeNode 12 85 12 [2,1,0,8,10,0,7,6,11,5,4] [] [] t149917 = true := by
  dsimp only [t149917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180954_ok,t180955_ok,t180956_ok]
  decide +kernel
def t149916 : CertTree := (.conflictDup 3 5 5 7)
theorem t149916_ok : checkTreeNode 12 85 12 [2,1,0,8,10,11,7,6,0,5,4] [] [] t149916 = true := by
  decide +kernel
def t149915 : CertTree := (.dual 1 [(1,p 0x94a4318c)] [])
theorem t149915_ok : checkTreeNode 12 85 12 [2,1,11,8,10,0,7,6,0,5,4] [] [] t149915 = true := by
  decide +kernel
def t149914 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149914_ok : checkTreeNode 12 85 12 [2,1,0,8,10,0,7,6,0,5,4] [11] [] t149914 = true := by
  decide +kernel
def t149913 : CertTree := (.conflictDup 4 6 7 9)
theorem t149913_ok : checkTreeNode 12 85 12 [2,1,0,0,10,7,8,6,11,5,4] [] [] t149913 = true := by
  decide +kernel
def t149912 : CertTree := (.conflictDup 3 5 5 8)
theorem t149912_ok : checkTreeNode 12 85 12 [2,1,0,11,10,7,8,6,0,5,4] [] [] t149912 = true := by
  decide +kernel
def t149911 : CertTree := (.conflictDup 0 3 6 8)
theorem t149911_ok : checkTreeNode 12 85 12 [2,1,11,0,10,7,8,6,0,5,4] [] [] t149911 = true := by
  decide +kernel
def t149910 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149910_ok : checkTreeNode 12 85 12 [2,1,0,0,10,7,8,6,0,5,4] [11] [] t149910 = true := by
  decide +kernel
def t149909 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t149909_ok : checkTreeNode 12 85 12 [2,1,0,10,0,7,8,6,11,5,4] [] [] t149909 = true := by
  decide +kernel
def t149908 : CertTree := (.conflictDup 3 5 5 8)
theorem t149908_ok : checkTreeNode 12 85 12 [2,1,0,10,11,7,8,6,0,5,4] [] [] t149908 = true := by
  decide +kernel
def t149907 : CertTree := (.conflictDup 0 3 6 8)
theorem t149907_ok : checkTreeNode 12 85 12 [2,1,11,10,0,7,8,6,0,5,4] [] [] t149907 = true := by
  decide +kernel
def t149906 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149906_ok : checkTreeNode 12 85 12 [2,1,0,10,0,7,8,6,0,5,4] [11] [] t149906 = true := by
  decide +kernel
def t149905 : CertTree := (.conflictDup 6 8 8 10)
theorem t149905_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,10,6,11,5,4] [] [] t149905 = true := by
  decide +kernel
def t149904 : CertTree := (.branch false t180951 [(2,t180952),(8,t180953)])
theorem t149904_ok : checkTreeNode 12 85 12 [2,1,0,11,8,7,10,6,0,5,4] [] [] t149904 = true := by
  dsimp only [t149904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180951_ok,t180952_ok,t180953_ok]
  decide +kernel
def t149903 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t149903_ok : checkTreeNode 12 85 12 [2,1,11,0,8,7,10,6,0,5,4] [] [] t149903 = true := by
  decide +kernel
def t149902 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149902_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,10,6,0,5,4] [11] [] t149902 = true := by
  decide +kernel
def t149901 : CertTree := (.branch false t180948 [(2,t180949),(6,t180950)])
theorem t149901_ok : checkTreeNode 12 85 12 [2,1,0,10,8,7,0,6,11,5,4] [] [] t149901 = true := by
  dsimp only [t149901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180948_ok,t180949_ok,t180950_ok]
  decide +kernel
def t149900 : CertTree := (.conflictDup 3 5 5 7)
theorem t149900_ok : checkTreeNode 12 85 12 [2,1,0,10,8,7,11,6,0,5,4] [] [] t149900 = true := by
  decide +kernel
def t149899 : CertTree := (.advance 1 3 t180947)
theorem t149899_ok : checkTreeNode 12 85 12 [2,1,11,10,8,7,0,6,0,5,4] [] [] t149899 = true := by
  dsimp only [t149899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180947_ok]
  decide +kernel
def t149898 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149898_ok : checkTreeNode 12 85 12 [2,1,0,10,8,7,0,6,0,5,4] [11] [] t149898 = true := by
  decide +kernel
def t149897 : CertTree := (.branch false t180944 [(2,t180945),(4,t180946)])
theorem t149897_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,11,6,10,5,4] [] [] t149897 = true := by
  dsimp only [t149897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180944_ok,t180945_ok,t180946_ok]
  decide +kernel
def t149896 : CertTree := (.conflictDup 3 5 8 11)
theorem t149896_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,0,6,10,5,4] [] [] t149896 = true := by
  decide +kernel
def t149895 : CertTree := (.conflictDup 2 4 8 11)
theorem t149895_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,0,6,10,5,4] [] [] t149895 = true := by
  decide +kernel
def t149894 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149894_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,0,6,10,5,4] [11] [] t149894 = true := by
  decide +kernel
def t149893 : CertTree := (.conflictDup 6 8 8 10)
theorem t149893_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,10,6,11,5,4] [] [] t149893 = true := by
  decide +kernel
def t149892 : CertTree := (.branch false t180941 [(2,t180942),(8,t180943)])
theorem t149892_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,10,6,0,5,4] [] [] t149892 = true := by
  dsimp only [t149892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180941_ok,t180942_ok,t180943_ok]
  decide +kernel
def t149891 : CertTree := (.advance 1 3 t180940)
theorem t149891_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,10,6,0,5,4] [] [] t149891 = true := by
  dsimp only [t149891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180940_ok]
  decide +kernel
def t149890 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149890_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,10,6,0,5,4] [11] [] t149890 = true := by
  decide +kernel
def t149889 : CertTree := (.conflictDup 4 6 7 9)
theorem t149889_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,0,6,11,5,4] [] [] t149889 = true := by
  decide +kernel
def t149888 : CertTree := (.conflictDup 4 6 6 8)
theorem t149888_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,11,6,0,5,4] [] [] t149888 = true := by
  decide +kernel
def t149887 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t149887_ok : checkTreeNode 12 85 12 [2,1,11,8,10,7,0,6,0,5,4] [] [] t149887 = true := by
  decide +kernel
def t149886 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149886_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,0,6,0,5,4] [11] [] t149886 = true := by
  decide +kernel
def t149885 : CertTree := (.conflictDup 5 7 8 11)
theorem t149885_ok : checkTreeNode 12 85 12 [2,1,0,0,7,11,8,6,10,5,4] [] [] t149885 = true := by
  decide +kernel
def t149884 : CertTree := (.branch false t180937 [(2,t180938),(5,t180939)])
theorem t149884_ok : checkTreeNode 12 85 12 [2,1,0,11,7,0,8,6,10,5,4] [] [] t149884 = true := by
  dsimp only [t149884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180937_ok,t180938_ok,t180939_ok]
  decide +kernel
def t149883 : CertTree := (.conflictDup 0 3 6 8)
theorem t149883_ok : checkTreeNode 12 85 12 [2,1,11,0,7,0,8,6,10,5,4] [] [] t149883 = true := by
  decide +kernel
def t149882 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t149882_ok : checkTreeNode 12 85 12 [2,1,0,0,7,0,8,6,10,5,4] [11] [] t149882 = true := by
  decide +kernel
def t149881 : CertTree := (.conflictDup 4 6 7 9)
theorem t149881_ok : checkTreeNode 12 85 12 [2,1,0,0,7,10,8,6,11,5,4] [] [] t149881 = true := by
  decide +kernel
def t149880 : CertTree := (.conflictDup 3 5 5 7)
theorem t149880_ok : checkTreeNode 12 85 12 [2,1,0,11,7,10,8,6,0,5,4] [] [] t149880 = true := by
  decide +kernel
def t149879 : CertTree := (.conflictDup 0 3 6 8)
theorem t149879_ok : checkTreeNode 12 85 12 [2,1,11,0,7,10,8,6,0,5,4] [] [] t149879 = true := by
  decide +kernel
def t149878 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149878_ok : checkTreeNode 12 85 12 [2,1,0,0,7,10,8,6,0,5,4] [11] [] t149878 = true := by
  decide +kernel
def t149877 : CertTree := (.conflictDup 3 5 7 9)
theorem t149877_ok : checkTreeNode 12 85 12 [2,1,0,10,7,0,8,6,11,5,4] [] [] t149877 = true := by
  decide +kernel
def t149876 : CertTree := (.branch false t180934 [(2,t180935),(8,t180936)])
theorem t149876_ok : checkTreeNode 12 85 12 [2,1,0,10,7,11,8,6,0,5,4] [] [] t149876 = true := by
  dsimp only [t149876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180934_ok,t180935_ok,t180936_ok]
  decide +kernel
def t149875 : CertTree := (.conflictDup 0 3 6 8)
theorem t149875_ok : checkTreeNode 12 85 12 [2,1,11,10,7,0,8,6,0,5,4] [] [] t149875 = true := by
  decide +kernel
def t149874 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149874_ok : checkTreeNode 12 85 12 [2,1,0,10,7,0,8,6,0,5,4] [11] [] t149874 = true := by
  decide +kernel
def t149873 : CertTree := (.conflictDup 6 8 8 10)
theorem t149873_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,10,6,11,5,4] [] [] t149873 = true := by
  decide +kernel
def t149872 : CertTree := (.conflictDup 3 5 5 7)
theorem t149872_ok : checkTreeNode 12 85 12 [2,1,0,11,7,8,10,6,0,5,4] [] [] t149872 = true := by
  decide +kernel
def t149871 : CertTree := (.advance 1 3 t180933)
theorem t149871_ok : checkTreeNode 12 85 12 [2,1,11,0,7,8,10,6,0,5,4] [] [] t149871 = true := by
  dsimp only [t149871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180933_ok]
  decide +kernel
def t149870 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t149870_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,10,6,0,5,4] [11] [] t149870 = true := by
  decide +kernel
def t149869 : CertTree := (.conflictDup 3 5 7 9)
theorem t149869_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,0,6,11,5,4] [] [] t149869 = true := by
  decide +kernel
def t149868 : CertTree := (.conflictDup 3 5 6 8)
theorem t149868_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,11,6,0,5,4] [] [] t149868 = true := by
  decide +kernel
def t149867 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t149867_ok : checkTreeNode 12 85 12 [2,1,11,10,7,8,0,6,0,5,4] [] [] t149867 = true := by
  decide +kernel
def t149866 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149866_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,0,6,0,5,4] [11] [] t149866 = true := by
  decide +kernel
def t149865 : CertTree := (.conflictDup 6 8 8 10)
theorem t149865_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,10,6,11,5,4] [] [] t149865 = true := by
  decide +kernel
def t149864 : CertTree := (.branch false t180930 [(2,t180931),(8,t180932)])
theorem t149864_ok : checkTreeNode 12 85 12 [2,1,0,8,7,11,10,6,0,5,4] [] [] t149864 = true := by
  dsimp only [t149864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180930_ok,t180931_ok,t180932_ok]
  decide +kernel
def t149863 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t149863_ok : checkTreeNode 12 85 12 [2,1,11,8,7,0,10,6,0,5,4] [] [] t149863 = true := by
  decide +kernel
def t149862 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149862_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,10,6,0,5,4] [11] [] t149862 = true := by
  decide +kernel
def t149861 : CertTree := (.conflictDup 4 6 7 9)
theorem t149861_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,0,6,11,5,4] [] [] t149861 = true := by
  decide +kernel
def t149860 : CertTree := (.conflictDup 4 6 6 8)
theorem t149860_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,11,6,0,5,4] [] [] t149860 = true := by
  decide +kernel
def t149859 : CertTree := (.dual 10000 [(741,p 0x5cb4a0890730839439c8),(740,p 0x2e5a5044839839ca),(371,p 0x5a523c739839ca)] [])
theorem t149859_ok : checkTreeNode 12 85 12 [2,1,11,8,7,10,0,6,0,5,4] [] [] t149859 = true := by
  decide +kernel
def t149858 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149858_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,0,6,0,5,4] [11] [] t149858 = true := by
  decide +kernel
def t149857 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t149857_ok : checkTreeNode 12 85 12 [2,1,0,7,0,10,8,6,11,5,4] [] [] t149857 = true := by
  decide +kernel
def t149856 : CertTree := (.conflictDup 3 5 5 7)
theorem t149856_ok : checkTreeNode 12 85 12 [2,1,0,7,11,10,8,6,0,5,4] [] [] t149856 = true := by
  decide +kernel
def t149855 : CertTree := (.conflictDup 0 3 6 8)
theorem t149855_ok : checkTreeNode 12 85 12 [2,1,11,7,0,10,8,6,0,5,4] [] [] t149855 = true := by
  decide +kernel
def t149854 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149854_ok : checkTreeNode 12 85 12 [2,1,0,7,0,10,8,6,0,5,4] [11] [] t149854 = true := by
  decide +kernel
def t149853 : CertTree := (.conflictDup 3 5 7 9)
theorem t149853_ok : checkTreeNode 12 85 12 [2,1,0,7,10,0,8,6,11,5,4] [] [] t149853 = true := by
  decide +kernel
def t149852 : CertTree := (.branch false t180927 [(2,t180928),(8,t180929)])
theorem t149852_ok : checkTreeNode 12 85 12 [2,1,0,7,10,11,8,6,0,5,4] [] [] t149852 = true := by
  dsimp only [t149852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180927_ok,t180928_ok,t180929_ok]
  decide +kernel
def t149851 : CertTree := (.conflictDup 0 3 6 8)
theorem t149851_ok : checkTreeNode 12 85 12 [2,1,11,7,10,0,8,6,0,5,4] [] [] t149851 = true := by
  decide +kernel
def t149850 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149850_ok : checkTreeNode 12 85 12 [2,1,0,7,10,0,8,6,0,5,4] [11] [] t149850 = true := by
  decide +kernel
def t149849 : CertTree := (.conflictDup 5 7 8 11)
theorem t149849_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,11,6,10,5,4] [] [] t149849 = true := by
  decide +kernel
def t149848 : CertTree := (.conflictDup 4 6 8 11)
theorem t149848_ok : checkTreeNode 12 85 12 [2,1,0,7,11,8,0,6,10,5,4] [] [] t149848 = true := by
  decide +kernel
def t149847 : CertTree := (.conflictDup 1 4 8 11)
theorem t149847_ok : checkTreeNode 12 85 12 [2,1,11,7,0,8,0,6,10,5,4] [] [] t149847 = true := by
  decide +kernel
def t149846 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149846_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,0,6,10,5,4] [11] [] t149846 = true := by
  decide +kernel
def t149845 : CertTree := (.conflictDup 6 8 8 10)
theorem t149845_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,10,6,11,5,4] [] [] t149845 = true := by
  decide +kernel
def t149844 : CertTree := (.conflictDup 3 5 5 7)
theorem t149844_ok : checkTreeNode 12 85 12 [2,1,0,7,11,8,10,6,0,5,4] [] [] t149844 = true := by
  decide +kernel
def t149843 : CertTree := (.conflictDup 2 4 5 7)
theorem t149843_ok : checkTreeNode 12 85 12 [2,1,11,7,0,8,10,6,0,5,4] [] [] t149843 = true := by
  decide +kernel
def t149842 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149842_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,10,6,0,5,4] [11] [] t149842 = true := by
  decide +kernel
def t149841 : CertTree := (.conflictDup 3 5 7 9)
theorem t149841_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,0,6,11,5,4] [] [] t149841 = true := by
  decide +kernel
def t149840 : CertTree := (.conflictDup 3 5 6 8)
theorem t149840_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,11,6,0,5,4] [] [] t149840 = true := by
  decide +kernel
def t149839 : CertTree := (.conflictDup 2 4 4 6)
theorem t149839_ok : checkTreeNode 12 85 12 [2,1,11,7,10,8,0,6,0,5,4] [] [] t149839 = true := by
  decide +kernel
def t149838 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149838_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,0,6,0,5,4] [11] [] t149838 = true := by
  decide +kernel
def t149837 : CertTree := (.conflictDup 6 8 8 10)
theorem t149837_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,10,6,11,5,4] [] [] t149837 = true := by
  decide +kernel
def t149836 : CertTree := (.branch false t180924 [(2,t180925),(8,t180926)])
theorem t149836_ok : checkTreeNode 12 85 12 [2,1,0,7,8,11,10,6,0,5,4] [] [] t149836 = true := by
  dsimp only [t149836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180924_ok,t180925_ok,t180926_ok]
  decide +kernel
def t149835 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t149835_ok : checkTreeNode 12 85 12 [2,1,11,7,8,0,10,6,0,5,4] [] [] t149835 = true := by
  decide +kernel
def t149834 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t149834_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,10,6,0,5,4] [11] [] t149834 = true := by
  decide +kernel
def t149833 : CertTree := (.branch false t180921 [(2,t180922),(6,t180923)])
theorem t149833_ok : checkTreeNode 12 85 12 [2,1,0,7,8,10,0,6,11,5,4] [] [] t149833 = true := by
  dsimp only [t149833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180921_ok,t180922_ok,t180923_ok]
  decide +kernel
def t149832 : CertTree := (.branch false t180918 [(2,t180919),(8,t180920)])
theorem t149832_ok : checkTreeNode 12 85 12 [2,1,0,7,8,10,11,6,0,5,4] [] [] t149832 = true := by
  dsimp only [t149832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180918_ok,t180919_ok,t180920_ok]
  decide +kernel
def t149831 : CertTree := (.conflictDup 2 4 4 6)
theorem t149831_ok : checkTreeNode 12 85 12 [2,1,11,7,8,10,0,6,0,5,4] [] [] t149831 = true := by
  decide +kernel
def t149830 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149830_ok : checkTreeNode 12 85 12 [2,1,0,7,8,10,0,6,0,5,4] [11] [] t149830 = true := by
  decide +kernel
def t110526 : CertTree := (.conflictDup 5 7 8 10)
theorem t110526_ok : checkTreeNode 12 85 11 [2,1,0,0,0,8,7,6,10,5,4] [] [] t110526 = true := by
  decide +kernel
def t110525 : CertTree := (.branch false t149934 [(2,t149935),(3,t149936),(8,t149937)])
theorem t110525_ok : checkTreeNode 12 85 11 [2,1,0,0,10,8,7,6,0,5,4] [] [] t110525 = true := by
  dsimp only [t110525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149934_ok,t149935_ok,t149936_ok,t149937_ok]
  decide +kernel
def t110524 : CertTree := (.branch false t149930 [(2,t149931),(4,t149932),(8,t149933)])
theorem t110524_ok : checkTreeNode 12 85 11 [2,1,0,10,0,8,7,6,0,5,4] [] [] t110524 = true := by
  dsimp only [t110524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149930_ok,t149931_ok,t149932_ok,t149933_ok]
  decide +kernel
def t110523 : CertTree := (.conflictDup 0 3 6 8)
theorem t110523_ok : checkTreeNode 12 85 11 [2,1,10,0,0,8,7,6,0,5,4] [] [] t110523 = true := by
  decide +kernel
def t110522 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t110522_ok : checkTreeNode 12 85 11 [2,1,0,0,0,8,7,6,0,5,4] [10] [] t110522 = true := by
  decide +kernel
def t110521 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t110521_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,7,6,10,5,4] [] [] t110521 = true := by
  decide +kernel
def t110520 : CertTree := (.branch false t149926 [(2,t149927),(3,t149928),(8,t149929)])
theorem t110520_ok : checkTreeNode 12 85 11 [2,1,0,0,8,10,7,6,0,5,4] [] [] t110520 = true := by
  dsimp only [t110520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149926_ok,t149927_ok,t149928_ok,t149929_ok]
  decide +kernel
def t110519 : CertTree := (.branch false t149922 [(2,t149923),(5,t149924),(8,t149925)])
theorem t110519_ok : checkTreeNode 12 85 11 [2,1,0,10,8,0,7,6,0,5,4] [] [] t110519 = true := by
  dsimp only [t110519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149922_ok,t149923_ok,t149924_ok,t149925_ok]
  decide +kernel
def t110518 : CertTree := (.conflictDup 0 3 6 8)
theorem t110518_ok : checkTreeNode 12 85 11 [2,1,10,0,8,0,7,6,0,5,4] [] [] t110518 = true := by
  decide +kernel
def t110517 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110517_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,7,6,0,5,4] [10] [] t110517 = true := by
  decide +kernel
def t110516 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t110516_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,7,6,10,5,4] [] [] t110516 = true := by
  decide +kernel
def t110515 : CertTree := (.branch false t149918 [(2,t149919),(4,t149920),(8,t149921)])
theorem t110515_ok : checkTreeNode 12 85 11 [2,1,0,8,0,10,7,6,0,5,4] [] [] t110515 = true := by
  dsimp only [t110515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149918_ok,t149919_ok,t149920_ok,t149921_ok]
  decide +kernel
def t110514 : CertTree := (.branch false t149914 [(2,t149915),(5,t149916),(8,t149917)])
theorem t110514_ok : checkTreeNode 12 85 11 [2,1,0,8,10,0,7,6,0,5,4] [] [] t110514 = true := by
  dsimp only [t110514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149914_ok,t149915_ok,t149916_ok,t149917_ok]
  decide +kernel
def t110513 : CertTree := (.conflictDup 0 3 6 8)
theorem t110513_ok : checkTreeNode 12 85 11 [2,1,10,8,0,0,7,6,0,5,4] [] [] t110513 = true := by
  decide +kernel
def t110512 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t110512_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,7,6,0,5,4] [10] [] t110512 = true := by
  decide +kernel
def t110511 : CertTree := (.conflictDup 5 7 8 10)
theorem t110511_ok : checkTreeNode 12 85 11 [2,1,0,0,0,7,8,6,10,5,4] [] [] t110511 = true := by
  decide +kernel
def t110510 : CertTree := (.branch false t149910 [(2,t149911),(3,t149912),(8,t149913)])
theorem t110510_ok : checkTreeNode 12 85 11 [2,1,0,0,10,7,8,6,0,5,4] [] [] t110510 = true := by
  dsimp only [t110510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149910_ok,t149911_ok,t149912_ok,t149913_ok]
  decide +kernel
def t110509 : CertTree := (.branch false t149906 [(2,t149907),(4,t149908),(8,t149909)])
theorem t110509_ok : checkTreeNode 12 85 11 [2,1,0,10,0,7,8,6,0,5,4] [] [] t110509 = true := by
  dsimp only [t110509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149906_ok,t149907_ok,t149908_ok,t149909_ok]
  decide +kernel
def t110508 : CertTree := (.dual 10000 [(909,p 0x2e5a5025271e58841842082102),(909,p 0x1725281a2108),(4546,p 0x162108)] [])
theorem t110508_ok : checkTreeNode 12 85 11 [2,1,10,0,0,7,8,6,0,5,4] [] [] t110508 = true := by
  decide +kernel
def t110507 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t110507_ok : checkTreeNode 12 85 11 [2,1,0,0,0,7,8,6,0,5,4] [10] [] t110507 = true := by
  decide +kernel
def t110506 : CertTree := (.conflictDup 4 6 8 10)
theorem t110506_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,0,6,10,5,4] [] [] t110506 = true := by
  decide +kernel
def t110505 : CertTree := (.branch false t149902 [(2,t149903),(3,t149904),(8,t149905)])
theorem t110505_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,10,6,0,5,4] [] [] t110505 = true := by
  dsimp only [t110505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149902_ok,t149903_ok,t149904_ok,t149905_ok]
  decide +kernel
def t110504 : CertTree := (.branch false t149898 [(2,t149899),(6,t149900),(8,t149901)])
theorem t110504_ok : checkTreeNode 12 85 11 [2,1,0,10,8,7,0,6,0,5,4] [] [] t110504 = true := by
  dsimp only [t110504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149898_ok,t149899_ok,t149900_ok,t149901_ok]
  decide +kernel
def t110503 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t110503_ok : checkTreeNode 12 85 11 [2,1,10,0,8,7,0,6,0,5,4] [] [] t110503 = true := by
  decide +kernel
def t110502 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110502_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,0,6,0,5,4] [10] [] t110502 = true := by
  decide +kernel
def t110501 : CertTree := (.branch false t149894 [(2,t149895),(4,t149896),(6,t149897)])
theorem t110501_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,0,6,10,5,4] [] [] t110501 = true := by
  dsimp only [t110501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149894_ok,t149895_ok,t149896_ok,t149897_ok]
  decide +kernel
def t110500 : CertTree := (.branch false t149890 [(2,t149891),(4,t149892),(8,t149893)])
theorem t110500_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,10,6,0,5,4] [] [] t110500 = true := by
  dsimp only [t110500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149890_ok,t149891_ok,t149892_ok,t149893_ok]
  decide +kernel
def t110499 : CertTree := (.branch false t149886 [(2,t149887),(6,t149888),(8,t149889)])
theorem t110499_ok : checkTreeNode 12 85 11 [2,1,0,8,10,7,0,6,0,5,4] [] [] t110499 = true := by
  dsimp only [t110499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149886_ok,t149887_ok,t149888_ok,t149889_ok]
  decide +kernel
def t110498 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t110498_ok : checkTreeNode 12 85 11 [2,1,10,8,0,7,0,6,0,5,4] [] [] t110498 = true := by
  decide +kernel
def t110497 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110497_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,0,6,0,5,4] [10] [] t110497 = true := by
  decide +kernel
def t110496 : CertTree := (.branch false t149882 [(2,t149883),(3,t149884),(5,t149885)])
theorem t110496_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,8,6,10,5,4] [] [] t110496 = true := by
  dsimp only [t110496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149882_ok,t149883_ok,t149884_ok,t149885_ok]
  decide +kernel
def t110495 : CertTree := (.branch false t149878 [(2,t149879),(3,t149880),(8,t149881)])
theorem t110495_ok : checkTreeNode 12 85 11 [2,1,0,0,7,10,8,6,0,5,4] [] [] t110495 = true := by
  dsimp only [t110495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149878_ok,t149879_ok,t149880_ok,t149881_ok]
  decide +kernel
def t110494 : CertTree := (.branch false t149874 [(2,t149875),(5,t149876),(8,t149877)])
theorem t110494_ok : checkTreeNode 12 85 11 [2,1,0,10,7,0,8,6,0,5,4] [] [] t110494 = true := by
  dsimp only [t110494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149874_ok,t149875_ok,t149876_ok,t149877_ok]
  decide +kernel
def t110493 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t110493_ok : checkTreeNode 12 85 11 [2,1,10,0,7,0,8,6,0,5,4] [] [] t110493 = true := by
  decide +kernel
def t110492 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110492_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,8,6,0,5,4] [10] [] t110492 = true := by
  decide +kernel
def t110491 : CertTree := (.conflictDup 4 6 8 10)
theorem t110491_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,0,6,10,5,4] [] [] t110491 = true := by
  decide +kernel
def t110490 : CertTree := (.branch false t149870 [(2,t149871),(3,t149872),(8,t149873)])
theorem t110490_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,10,6,0,5,4] [] [] t110490 = true := by
  dsimp only [t110490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149870_ok,t149871_ok,t149872_ok,t149873_ok]
  decide +kernel
def t110489 : CertTree := (.branch false t149866 [(2,t149867),(6,t149868),(8,t149869)])
theorem t110489_ok : checkTreeNode 12 85 11 [2,1,0,10,7,8,0,6,0,5,4] [] [] t110489 = true := by
  dsimp only [t110489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149866_ok,t149867_ok,t149868_ok,t149869_ok]
  decide +kernel
def t110488 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t110488_ok : checkTreeNode 12 85 11 [2,1,10,0,7,8,0,6,0,5,4] [] [] t110488 = true := by
  decide +kernel
def t110487 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110487_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,0,6,0,5,4] [10] [] t110487 = true := by
  decide +kernel
def t110486 : CertTree := (.conflictDup 3 5 8 10)
theorem t110486_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,0,6,10,5,4] [] [] t110486 = true := by
  decide +kernel
def t110485 : CertTree := (.branch false t149862 [(2,t149863),(5,t149864),(8,t149865)])
theorem t110485_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,10,6,0,5,4] [] [] t110485 = true := by
  dsimp only [t110485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149862_ok,t149863_ok,t149864_ok,t149865_ok]
  decide +kernel
def t110484 : CertTree := (.branch false t149858 [(2,t149859),(6,t149860),(8,t149861)])
theorem t110484_ok : checkTreeNode 12 85 11 [2,1,0,8,7,10,0,6,0,5,4] [] [] t110484 = true := by
  dsimp only [t110484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149858_ok,t149859_ok,t149860_ok,t149861_ok]
  decide +kernel
def t110483 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t110483_ok : checkTreeNode 12 85 11 [2,1,10,8,7,0,0,6,0,5,4] [] [] t110483 = true := by
  decide +kernel
def t110482 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t110482_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,0,6,0,5,4] [10] [] t110482 = true := by
  decide +kernel
def t110481 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t110481_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,8,6,10,5,4] [] [] t110481 = true := by
  decide +kernel
def t110480 : CertTree := (.branch false t149854 [(2,t149855),(4,t149856),(8,t149857)])
theorem t110480_ok : checkTreeNode 12 85 11 [2,1,0,7,0,10,8,6,0,5,4] [] [] t110480 = true := by
  dsimp only [t110480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149854_ok,t149855_ok,t149856_ok,t149857_ok]
  decide +kernel
def t110479 : CertTree := (.branch false t149850 [(2,t149851),(5,t149852),(8,t149853)])
theorem t110479_ok : checkTreeNode 12 85 11 [2,1,0,7,10,0,8,6,0,5,4] [] [] t110479 = true := by
  dsimp only [t110479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149850_ok,t149851_ok,t149852_ok,t149853_ok]
  decide +kernel
def t110478 : CertTree := (.dual 5 [(1,p 0x5ca4a07962948),(3,p 0x1a294a)] [])
theorem t110478_ok : checkTreeNode 12 85 11 [2,1,10,7,0,0,8,6,0,5,4] [] [] t110478 = true := by
  decide +kernel
def t110477 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t110477_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,8,6,0,5,4] [10] [] t110477 = true := by
  decide +kernel
def t110476 : CertTree := (.branch false t149846 [(2,t149847),(4,t149848),(6,t149849)])
theorem t110476_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,0,6,10,5,4] [] [] t110476 = true := by
  dsimp only [t110476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149846_ok,t149847_ok,t149848_ok,t149849_ok]
  decide +kernel
def t110475 : CertTree := (.branch false t149842 [(2,t149843),(4,t149844),(8,t149845)])
theorem t110475_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,10,6,0,5,4] [] [] t110475 = true := by
  dsimp only [t110475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149842_ok,t149843_ok,t149844_ok,t149845_ok]
  decide +kernel
def t110474 : CertTree := (.branch false t149838 [(2,t149839),(6,t149840),(8,t149841)])
theorem t110474_ok : checkTreeNode 12 85 11 [2,1,0,7,10,8,0,6,0,5,4] [] [] t110474 = true := by
  dsimp only [t110474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149838_ok,t149839_ok,t149840_ok,t149841_ok]
  decide +kernel
def t110473 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a3148),(1,p 0x739c294a)] [])
theorem t110473_ok : checkTreeNode 12 85 11 [2,1,10,7,0,8,0,6,0,5,4] [] [] t110473 = true := by
  decide +kernel
def t110472 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110472_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,0,6,0,5,4] [10] [] t110472 = true := by
  decide +kernel
def t110471 : CertTree := (.conflictDup 3 5 8 10)
theorem t110471_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,0,6,10,5,4] [] [] t110471 = true := by
  decide +kernel
def t110470 : CertTree := (.branch false t149834 [(2,t149835),(5,t149836),(8,t149837)])
theorem t110470_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,10,6,0,5,4] [] [] t110470 = true := by
  dsimp only [t110470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149834_ok,t149835_ok,t149836_ok,t149837_ok]
  decide +kernel
def t110469 : CertTree := (.branch false t149830 [(2,t149831),(6,t149832),(8,t149833)])
theorem t110469_ok : checkTreeNode 12 85 11 [2,1,0,7,8,10,0,6,0,5,4] [] [] t110469 = true := by
  dsimp only [t110469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149830_ok,t149831_ok,t149832_ok,t149833_ok]
  decide +kernel
def t110468 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t110468_ok : checkTreeNode 12 85 11 [2,1,10,7,8,0,0,6,0,5,4] [] [] t110468 = true := by
  decide +kernel
def t110467 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t110467_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,0,6,0,5,4] [10] [] t110467 = true := by
  decide +kernel
def t72465 : CertTree := (.branch false t110522 [(2,t110523),(3,t110524),(4,t110525),(8,t110526)])
theorem t72465_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,7,6,0,5,4] [] [] t72465 = true := by
  dsimp only [t72465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110522_ok,t110523_ok,t110524_ok,t110525_ok,t110526_ok]
  decide +kernel
def t72464 : CertTree := (.branch false t110517 [(2,t110518),(3,t110519),(5,t110520),(8,t110521)])
theorem t72464_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,7,6,0,5,4] [] [] t72464 = true := by
  dsimp only [t72464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110517_ok,t110518_ok,t110519_ok,t110520_ok,t110521_ok]
  decide +kernel
def t72463 : CertTree := (.branch false t110512 [(2,t110513),(4,t110514),(5,t110515),(8,t110516)])
theorem t72463_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,7,6,0,5,4] [] [] t72463 = true := by
  dsimp only [t72463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110512_ok,t110513_ok,t110514_ok,t110515_ok,t110516_ok]
  decide +kernel
def t72462 : CertTree := (.branch false t110507 [(2,t110508),(3,t110509),(4,t110510),(8,t110511)])
theorem t72462_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,8,6,0,5,4] [] [] t72462 = true := by
  dsimp only [t72462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110507_ok,t110508_ok,t110509_ok,t110510_ok,t110511_ok]
  decide +kernel
def t72461 : CertTree := (.branch false t110502 [(2,t110503),(3,t110504),(6,t110505),(8,t110506)])
theorem t72461_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,0,6,0,5,4] [] [] t72461 = true := by
  dsimp only [t72461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110502_ok,t110503_ok,t110504_ok,t110505_ok,t110506_ok]
  decide +kernel
def t72460 : CertTree := (.branch false t110497 [(2,t110498),(4,t110499),(6,t110500),(8,t110501)])
theorem t72460_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,6,0,5,4] [] [] t72460 = true := by
  dsimp only [t72460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110497_ok,t110498_ok,t110499_ok,t110500_ok,t110501_ok]
  decide +kernel
def t72459 : CertTree := (.branch false t110492 [(2,t110493),(3,t110494),(5,t110495),(8,t110496)])
theorem t72459_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,8,6,0,5,4] [] [] t72459 = true := by
  dsimp only [t72459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110492_ok,t110493_ok,t110494_ok,t110495_ok,t110496_ok]
  decide +kernel
def t72458 : CertTree := (.branch false t110487 [(2,t110488),(3,t110489),(6,t110490),(8,t110491)])
theorem t72458_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,6,0,5,4] [] [] t72458 = true := by
  dsimp only [t72458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110487_ok,t110488_ok,t110489_ok,t110490_ok,t110491_ok]
  decide +kernel
def t72457 : CertTree := (.branch false t110482 [(2,t110483),(5,t110484),(6,t110485),(8,t110486)])
theorem t72457_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,0,6,0,5,4] [] [] t72457 = true := by
  dsimp only [t72457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110482_ok,t110483_ok,t110484_ok,t110485_ok,t110486_ok]
  decide +kernel
def t72456 : CertTree := (.branch false t110477 [(2,t110478),(4,t110479),(5,t110480),(8,t110481)])
theorem t72456_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,8,6,0,5,4] [] [] t72456 = true := by
  dsimp only [t72456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110477_ok,t110478_ok,t110479_ok,t110480_ok,t110481_ok]
  decide +kernel
def t72455 : CertTree := (.branch false t110472 [(2,t110473),(4,t110474),(6,t110475),(8,t110476)])
theorem t72455_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,0,6,0,5,4] [] [] t72455 = true := by
  dsimp only [t72455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110472_ok,t110473_ok,t110474_ok,t110475_ok,t110476_ok]
  decide +kernel
def t72454 : CertTree := (.branch false t110467 [(2,t110468),(5,t110469),(6,t110470),(8,t110471)])
theorem t72454_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,0,6,0,5,4] [] [] t72454 = true := by
  dsimp only [t72454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110467_ok,t110468_ok,t110469_ok,t110470_ok,t110471_ok]
  decide +kernel
def t38979 : CertTree := (.conflictDup 6 8 8 10)
theorem t38979_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,6,8,5,4] [] [] t38979 = true := by
  decide +kernel
def t38978 : CertTree := (.advance 9 11 t72465)
theorem t38978_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,7,6,0,5,4] [] [] t38978 = true := by
  dsimp only [t38978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72465_ok]
  decide +kernel
def t38977 : CertTree := (.advance 9 11 t72464)
theorem t38977_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,7,6,0,5,4] [] [] t38977 = true := by
  dsimp only [t38977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72464_ok]
  decide +kernel
def t38976 : CertTree := (.advance 9 11 t72463)
theorem t38976_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,7,6,0,5,4] [] [] t38976 = true := by
  dsimp only [t38976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72463_ok]
  decide +kernel
def t38975 : CertTree := (.conflictDup 1 3 9 11)
theorem t38975_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,7,6,0,5,4] [] [] t38975 = true := by
  decide +kernel
def t38974 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t38974_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,6,0,5,4] [8] [] t38974 = true := by
  decide +kernel
def t38973 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t38973_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,6,8,5,4] [] [] t38973 = true := by
  decide +kernel
def t38972 : CertTree := (.advance 9 11 t72462)
theorem t38972_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,8,6,0,5,4] [] [] t38972 = true := by
  dsimp only [t38972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72462_ok]
  decide +kernel
def t38971 : CertTree := (.advance 9 11 t72461)
theorem t38971_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,0,6,0,5,4] [] [] t38971 = true := by
  dsimp only [t38971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72461_ok]
  decide +kernel
def t38970 : CertTree := (.advance 9 11 t72460)
theorem t38970_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,0,6,0,5,4] [] [] t38970 = true := by
  dsimp only [t38970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72460_ok]
  decide +kernel
def t38969 : CertTree := (.conflictDup 1 3 9 11)
theorem t38969_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,0,6,0,5,4] [] [] t38969 = true := by
  decide +kernel
def t38968 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t38968_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,6,0,5,4] [8] [] t38968 = true := by
  decide +kernel
def t38967 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t38967_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,6,8,5,4] [] [] t38967 = true := by
  decide +kernel
def t38966 : CertTree := (.advance 9 11 t72459)
theorem t38966_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,8,6,0,5,4] [] [] t38966 = true := by
  dsimp only [t38966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72459_ok]
  decide +kernel
def t38965 : CertTree := (.advance 9 11 t72458)
theorem t38965_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,0,6,0,5,4] [] [] t38965 = true := by
  dsimp only [t38965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72458_ok]
  decide +kernel
def t38964 : CertTree := (.advance 9 11 t72457)
theorem t38964_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,0,6,0,5,4] [] [] t38964 = true := by
  dsimp only [t38964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72457_ok]
  decide +kernel
def t38963 : CertTree := (.conflictDup 1 3 9 11)
theorem t38963_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,0,6,0,5,4] [] [] t38963 = true := by
  decide +kernel
def t38962 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t38962_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,6,0,5,4] [8] [] t38962 = true := by
  decide +kernel
def t38961 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t38961_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,6,8,5,4] [] [] t38961 = true := by
  decide +kernel
def t38960 : CertTree := (.advance 9 11 t72456)
theorem t38960_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,8,6,0,5,4] [] [] t38960 = true := by
  dsimp only [t38960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72456_ok]
  decide +kernel
def t38959 : CertTree := (.advance 9 11 t72455)
theorem t38959_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,0,6,0,5,4] [] [] t38959 = true := by
  dsimp only [t38959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72455_ok]
  decide +kernel
def t38958 : CertTree := (.advance 9 11 t72454)
theorem t38958_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,0,6,0,5,4] [] [] t38958 = true := by
  dsimp only [t38958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72454_ok]
  decide +kernel
def t38957 : CertTree := (.conflictDup 1 3 9 11)
theorem t38957_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,0,6,0,5,4] [] [] t38957 = true := by
  decide +kernel
def t38956 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t38956_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,6,0,5,4] [8] [] t38956 = true := by
  decide +kernel
def t19329 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t19329_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,6,7,5,4] [] [] t19329 = true := by
  decide +kernel
def t19328 : CertTree := (.branch false t38974 [(2,t38975),(3,t38976),(4,t38977),(5,t38978),(8,t38979)])
theorem t19328_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,7,6,0,5,4] [] [] t19328 = true := by
  dsimp only [t19328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38974_ok,t38975_ok,t38976_ok,t38977_ok,t38978_ok,t38979_ok]
  decide +kernel
def t19327 : CertTree := (.branch false t38968 [(2,t38969),(3,t38970),(4,t38971),(6,t38972),(8,t38973)])
theorem t19327_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,0,6,0,5,4] [] [] t19327 = true := by
  dsimp only [t19327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38968_ok,t38969_ok,t38970_ok,t38971_ok,t38972_ok,t38973_ok]
  decide +kernel
def t19326 : CertTree := (.branch false t38962 [(2,t38963),(3,t38964),(5,t38965),(6,t38966),(8,t38967)])
theorem t19326_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,0,6,0,5,4] [] [] t19326 = true := by
  dsimp only [t19326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38962_ok,t38963_ok,t38964_ok,t38965_ok,t38966_ok,t38967_ok]
  decide +kernel
def t19325 : CertTree := (.branch false t38956 [(2,t38957),(4,t38958),(5,t38959),(6,t38960),(8,t38961)])
theorem t19325_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,0,6,0,5,4] [] [] t19325 = true := by
  dsimp only [t19325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38956_ok,t38957_ok,t38958_ok,t38959_ok,t38960_ok,t38961_ok]
  decide +kernel
def t19324 : CertTree := (.dual 1 [(1,p 0x25291e6962108)] [])
theorem t19324_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,0,6,0,5,4] [] [] t19324 = true := by
  decide +kernel
def t19323 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t19323_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,6,0,5,4] [7] [] t19323 = true := by
  decide +kernel
def t8898 : CertTree := (.branch false t19323 [(2,t19324),(3,t19325),(4,t19326),(5,t19327),(6,t19328),(8,t19329)])
theorem t8898_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,6,0,5,4] [] [] t8898 = true := by
  dsimp only [t8898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19323_ok,t19324_ok,t19325_ok,t19326_ok,t19327_ok,t19328_ok,t19329_ok]
  decide +kernel
end Pure12L85
