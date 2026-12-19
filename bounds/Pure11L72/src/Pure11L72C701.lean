import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226508 : CertTree := (.conflictDup 2 5 5 9)
theorem t226508_ok : checkTreeNode 11 72 16 [1,3,10,15,6,12,8,9,2,5] [] [] t226508 = true := by
  decide +kernel
def t226507 : CertTree := (.dual 1 [] [])
theorem t226507_ok : checkTreeNode 11 72 16 [1,3,10,0,6,12,8,9,2,5] [15] [] t226507 = true := by
  decide +kernel
def t226506 : CertTree := (.conflictDup 0 5 5 8)
theorem t226506_ok : checkTreeNode 11 72 16 [1,3,10,12,6,15,8,9,2,5] [] [] t226506 = true := by
  decide +kernel
def t226505 : CertTree := (.dual 1 [] [])
theorem t226505_ok : checkTreeNode 11 72 16 [1,3,10,12,6,0,8,9,2,5] [15] [] t226505 = true := by
  decide +kernel
def t226504 : CertTree := (.conflictDup 1 3 7 10)
theorem t226504_ok : checkTreeNode 11 72 16 [1,3,15,10,6,8,9,11,2,5] [12] [] t226504 = true := by
  decide +kernel
def t226503 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226503_ok : checkTreeNode 11 72 16 [1,3,0,10,6,8,9,11,2,5] [15,12] [] t226503 = true := by
  decide +kernel
def t226502 : CertTree := (.conflictDup 1 3 7 10)
theorem t226502_ok : checkTreeNode 11 72 16 [1,3,15,8,6,10,9,11,2,5] [12] [] t226502 = true := by
  decide +kernel
def t226501 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226501_ok : checkTreeNode 11 72 16 [1,3,0,8,6,10,9,11,2,5] [15,12] [] t226501 = true := by
  decide +kernel
def t221881 : CertTree := (.branch false t226507 [(3,t226508)])
theorem t221881_ok : checkTreeNode 11 72 15 [1,3,10,0,6,12,8,9,2,5] [] [] t221881 = true := by
  dsimp only [t221881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226507_ok,t226508_ok]
  decide +kernel
def t221880 : CertTree := (.branch false t226505 [(5,t226506)])
theorem t221880_ok : checkTreeNode 11 72 15 [1,3,10,12,6,0,8,9,2,5] [] [] t221880 = true := by
  dsimp only [t221880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226505_ok,t226506_ok]
  decide +kernel
def t221879 : CertTree := (.branch false t226503 [(2,t226504)])
theorem t221879_ok : checkTreeNode 11 72 15 [1,3,0,10,6,8,9,11,2,5] [12] [] t221879 = true := by
  dsimp only [t221879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226503_ok,t226504_ok]
  decide +kernel
def t221878 : CertTree := (.branch false t226501 [(2,t226502)])
theorem t221878_ok : checkTreeNode 11 72 15 [1,3,0,8,6,10,9,11,2,5] [12] [] t221878 = true := by
  dsimp only [t221878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226501_ok,t226502_ok]
  decide +kernel
def t221877 : CertTree := (.conflictDup 3 5 7 10)
theorem t221877_ok : checkTreeNode 11 72 15 [1,3,8,14,6,10,9,13,2,5] [] [] t221877 = true := by
  decide +kernel
def t221876 : CertTree := (.dual 1 [] [])
theorem t221876_ok : checkTreeNode 11 72 15 [1,3,8,0,6,10,9,13,2,5] [14] [] t221876 = true := by
  decide +kernel
def t211054 : CertTree := (.advance 0 3 t221881)
theorem t211054_ok : checkTreeNode 11 72 14 [1,3,10,0,6,12,8,9,2,5] [] [] t211054 = true := by
  dsimp only [t211054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221881_ok]
  decide +kernel
def t211053 : CertTree := (.advance 0 3 t221880)
theorem t211053_ok : checkTreeNode 11 72 14 [1,3,10,12,6,0,8,9,2,5] [] [] t211053 = true := by
  dsimp only [t211053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221880_ok]
  decide +kernel
def t211052 : CertTree := (.conflictDup 0 4 6 10)
theorem t211052_ok : checkTreeNode 11 72 14 [1,3,13,10,6,9,8,12,2,5] [11] [] t211052 = true := by
  decide +kernel
def t211051 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211051_ok : checkTreeNode 11 72 14 [1,3,0,10,6,9,8,12,2,5] [13,11] [] t211051 = true := by
  decide +kernel
def t211050 : CertTree := (.conflictDup 2 4 6 9)
theorem t211050_ok : checkTreeNode 11 72 14 [1,3,13,9,6,10,8,12,2,5] [11] [] t211050 = true := by
  decide +kernel
def t211049 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211049_ok : checkTreeNode 11 72 14 [1,3,0,9,6,10,8,12,2,5] [13,11] [] t211049 = true := by
  decide +kernel
def t211048 : CertTree := (.advance 4 6 t221879)
theorem t211048_ok : checkTreeNode 11 72 14 [1,3,0,10,6,8,9,11,2,5] [12] [] t211048 = true := by
  dsimp only [t211048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221879_ok]
  decide +kernel
def t211047 : CertTree := (.advance 3 5 t221878)
theorem t211047_ok : checkTreeNode 11 72 14 [1,3,0,8,6,10,9,11,2,5] [12] [] t211047 = true := by
  dsimp only [t211047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221878_ok]
  decide +kernel
def t211046 : CertTree := (.branch false t221876 [(3,t221877)])
theorem t211046_ok : checkTreeNode 11 72 14 [1,3,8,0,6,10,9,13,2,5] [] [] t211046 = true := by
  dsimp only [t211046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221876_ok,t221877_ok]
  decide +kernel
def t211045 : CertTree := (.conflictDup 3 5 5 7)
theorem t211045_ok : checkTreeNode 11 72 14 [1,3,8,13,6,10,9,0,2,5] [] [] t211045 = true := by
  decide +kernel
def t211044 : CertTree := (.dual 1 [] [])
theorem t211044_ok : checkTreeNode 11 72 14 [1,3,8,0,6,10,9,0,2,5] [13] [] t211044 = true := by
  decide +kernel
def t211043 : CertTree := (.conflictDup 2 5 6 9)
theorem t211043_ok : checkTreeNode 11 72 14 [1,3,8,10,6,0,9,13,2,5] [] [] t211043 = true := by
  decide +kernel
def t211042 : CertTree := (.conflictDup 0 4 5 7)
theorem t211042_ok : checkTreeNode 11 72 14 [1,3,8,10,6,13,9,0,2,5] [] [] t211042 = true := by
  decide +kernel
def t211041 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t211041_ok : checkTreeNode 11 72 14 [1,3,8,10,6,0,9,0,2,5] [13] [] t211041 = true := by
  decide +kernel
def t211040 : CertTree := (.conflictDup 4 6 7 9)
theorem t211040_ok : checkTreeNode 11 72 14 [1,3,8,0,6,9,10,13,2,5] [] [] t211040 = true := by
  decide +kernel
def t211039 : CertTree := (.conflictDup 3 5 5 7)
theorem t211039_ok : checkTreeNode 11 72 14 [1,3,8,13,6,9,10,0,2,5] [] [] t211039 = true := by
  decide +kernel
def t211038 : CertTree := (.dual 1 [] [])
theorem t211038_ok : checkTreeNode 11 72 14 [1,3,8,0,6,9,10,0,2,5] [13] [] t211038 = true := by
  decide +kernel
def t211037 : CertTree := (.conflictDup 1 4 7 10)
theorem t211037_ok : checkTreeNode 11 72 14 [1,3,8,9,6,0,10,13,2,5] [] [] t211037 = true := by
  decide +kernel
def t211036 : CertTree := (.conflictDup 2 5 5 7)
theorem t211036_ok : checkTreeNode 11 72 14 [1,3,8,9,6,13,10,0,2,5] [] [] t211036 = true := by
  decide +kernel
def t211035 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t211035_ok : checkTreeNode 11 72 14 [1,3,8,9,6,0,10,0,2,5] [13] [] t211035 = true := by
  decide +kernel
def t189971 : CertTree := (.advance 1 3 t211054)
theorem t189971_ok : checkTreeNode 11 72 13 [1,3,10,0,6,12,8,9,2,5] [] [] t189971 = true := by
  dsimp only [t189971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211054_ok]
  decide +kernel
def t189970 : CertTree := (.advance 1 3 t211053)
theorem t189970_ok : checkTreeNode 11 72 13 [1,3,10,12,6,0,8,9,2,5] [] [] t189970 = true := by
  dsimp only [t189970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211053_ok]
  decide +kernel
def t189969 : CertTree := (.dual 2 [(1,p 0x1cc6122106)] [])
theorem t189969_ok : checkTreeNode 11 72 13 [1,3,10,0,6,0,8,9,2,5] [12] [] t189969 = true := by
  decide +kernel
def t189968 : CertTree := (.conflictDup 0 4 6 10)
theorem t189968_ok : checkTreeNode 11 72 13 [1,3,12,10,6,9,8,11,2,5] [] [] t189968 = true := by
  decide +kernel
def t189967 : CertTree := (.dual 3 [(1,p 0x1c318818c2)] [])
theorem t189967_ok : checkTreeNode 11 72 13 [1,3,0,10,6,9,8,11,2,5] [12] [] t189967 = true := by
  decide +kernel
def t189966 : CertTree := (.branch false t211051 [(2,t211052)])
theorem t189966_ok : checkTreeNode 11 72 13 [1,3,0,10,6,9,8,12,2,5] [11] [] t189966 = true := by
  dsimp only [t189966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211051_ok,t211052_ok]
  decide +kernel
def t189965 : CertTree := (.conflictDup 1 3 4 6)
theorem t189965_ok : checkTreeNode 11 72 13 [1,3,12,10,6,9,8,0,2,5] [11] [] t189965 = true := by
  decide +kernel
def t189964 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189964_ok : checkTreeNode 11 72 13 [1,3,0,10,6,9,8,0,2,5] [12,11] [] t189964 = true := by
  decide +kernel
def t189963 : CertTree := (.branch false t211049 [(2,t211050)])
theorem t189963_ok : checkTreeNode 11 72 13 [1,3,0,9,6,10,8,12,2,5] [11] [] t189963 = true := by
  dsimp only [t189963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211049_ok,t211050_ok]
  decide +kernel
def t189962 : CertTree := (.conflictDup 1 4 4 7)
theorem t189962_ok : checkTreeNode 11 72 13 [1,3,12,9,6,10,8,0,2,5] [11] [] t189962 = true := by
  decide +kernel
def t189961 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189961_ok : checkTreeNode 11 72 13 [1,3,0,9,6,10,8,0,2,5] [12,11] [] t189961 = true := by
  decide +kernel
def t189960 : CertTree := (.conflictDup 5 7 7 10)
theorem t189960_ok : checkTreeNode 11 72 13 [1,3,0,9,6,11,8,12,2,5] [10] [] t189960 = true := by
  decide +kernel
def t189959 : CertTree := (.conflictDup 0 4 4 7)
theorem t189959_ok : checkTreeNode 11 72 13 [1,3,12,9,6,11,8,0,2,5] [10] [] t189959 = true := by
  decide +kernel
def t189958 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189958_ok : checkTreeNode 11 72 13 [1,3,0,9,6,11,8,0,2,5] [12,10] [] t189958 = true := by
  decide +kernel
def t189957 : CertTree := (.conflictDup 3 6 6 10)
theorem t189957_ok : checkTreeNode 11 72 13 [1,3,0,12,6,8,10,9,2,5] [] [] t189957 = true := by
  decide +kernel
def t189956 : CertTree := (.conflictDup 0 3 7 10)
theorem t189956_ok : checkTreeNode 11 72 13 [1,3,12,0,6,8,10,9,2,5] [] [] t189956 = true := by
  decide +kernel
def t189955 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t189955_ok : checkTreeNode 11 72 13 [1,3,0,0,6,8,10,9,2,5] [12] [] t189955 = true := by
  decide +kernel
def t189954 : CertTree := (.conflictDup 2 4 6 9)
theorem t189954_ok : checkTreeNode 11 72 13 [1,3,12,10,6,8,9,11,2,5] [] [] t189954 = true := by
  decide +kernel
def t189953 : CertTree := (.advance 7 9 t211048)
theorem t189953_ok : checkTreeNode 11 72 13 [1,3,0,10,6,8,9,11,2,5] [12] [] t189953 = true := by
  dsimp only [t189953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211048_ok]
  decide +kernel
def t189952 : CertTree := (.conflictDup 4 6 7 9)
theorem t189952_ok : checkTreeNode 11 72 13 [1,3,0,10,6,8,9,12,2,5] [11] [] t189952 = true := by
  decide +kernel
def t189951 : CertTree := (.conflictDup 0 3 3 5)
theorem t189951_ok : checkTreeNode 11 72 13 [1,3,12,10,6,8,9,0,2,5] [11] [] t189951 = true := by
  decide +kernel
def t189950 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189950_ok : checkTreeNode 11 72 13 [1,3,0,10,6,8,9,0,2,5] [12,11] [] t189950 = true := by
  decide +kernel
def t189949 : CertTree := (.conflictDup 4 6 7 9)
theorem t189949_ok : checkTreeNode 11 72 13 [1,3,0,9,6,8,10,12,2,5] [11] [] t189949 = true := by
  decide +kernel
def t189948 : CertTree := (.conflictDup 1 4 4 7)
theorem t189948_ok : checkTreeNode 11 72 13 [1,3,12,9,6,8,10,0,2,5] [11] [] t189948 = true := by
  decide +kernel
def t189947 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189947_ok : checkTreeNode 11 72 13 [1,3,0,9,6,8,10,0,2,5] [12,11] [] t189947 = true := by
  decide +kernel
def t189946 : CertTree := (.conflictDup 3 6 6 10)
theorem t189946_ok : checkTreeNode 11 72 13 [1,3,0,8,6,12,10,9,2,5] [] [] t189946 = true := by
  decide +kernel
def t189945 : CertTree := (.conflictDup 0 3 7 10)
theorem t189945_ok : checkTreeNode 11 72 13 [1,3,12,8,6,0,10,9,2,5] [] [] t189945 = true := by
  decide +kernel
def t189944 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t189944_ok : checkTreeNode 11 72 13 [1,3,0,8,6,0,10,9,2,5] [12] [] t189944 = true := by
  decide +kernel
def t189943 : CertTree := (.conflictDup 2 4 6 8)
theorem t189943_ok : checkTreeNode 11 72 13 [1,3,12,8,6,10,9,11,2,5] [] [] t189943 = true := by
  decide +kernel
def t189942 : CertTree := (.advance 7 9 t211047)
theorem t189942_ok : checkTreeNode 11 72 13 [1,3,0,8,6,10,9,11,2,5] [12] [] t189942 = true := by
  dsimp only [t189942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211047_ok]
  decide +kernel
def t189941 : CertTree := (.conflictDup 5 7 7 10)
theorem t189941_ok : checkTreeNode 11 72 13 [1,3,0,8,6,10,9,12,2,5] [11] [] t189941 = true := by
  decide +kernel
def t189940 : CertTree := (.conflictDup 0 3 4 6)
theorem t189940_ok : checkTreeNode 11 72 13 [1,3,12,8,6,10,9,0,2,5] [11] [] t189940 = true := by
  decide +kernel
def t189939 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189939_ok : checkTreeNode 11 72 13 [1,3,0,8,6,10,9,0,2,5] [12,11] [] t189939 = true := by
  decide +kernel
def t189938 : CertTree := (.conflictDup 3 5 7 9)
theorem t189938_ok : checkTreeNode 11 72 13 [1,3,0,8,6,11,9,12,2,5] [10] [] t189938 = true := by
  decide +kernel
def t189937 : CertTree := (.conflictDup 2 4 5 7)
theorem t189937_ok : checkTreeNode 11 72 13 [1,3,12,8,6,11,9,0,2,5] [10] [] t189937 = true := by
  decide +kernel
def t189936 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189936_ok : checkTreeNode 11 72 13 [1,3,0,8,6,11,9,0,2,5] [12,10] [] t189936 = true := by
  decide +kernel
def t189935 : CertTree := (.conflictDup 5 7 7 10)
theorem t189935_ok : checkTreeNode 11 72 13 [1,3,0,8,6,9,10,12,2,5] [11] [] t189935 = true := by
  decide +kernel
def t189934 : CertTree := (.conflictDup 1 3 4 6)
theorem t189934_ok : checkTreeNode 11 72 13 [1,3,12,8,6,9,10,0,2,5] [11] [] t189934 = true := by
  decide +kernel
def t189933 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t189933_ok : checkTreeNode 11 72 13 [1,3,0,8,6,9,10,0,2,5] [12,11] [] t189933 = true := by
  decide +kernel
def t189932 : CertTree := (.branch false t211044 [(3,t211045),(7,t211046)])
theorem t189932_ok : checkTreeNode 11 72 13 [1,3,8,0,6,10,9,0,2,5] [] [] t189932 = true := by
  dsimp only [t189932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211044_ok,t211045_ok,t211046_ok]
  decide +kernel
def t189931 : CertTree := (.branch false t211041 [(5,t211042),(7,t211043)])
theorem t189931_ok : checkTreeNode 11 72 13 [1,3,8,10,6,0,9,0,2,5] [] [] t189931 = true := by
  dsimp only [t189931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211041_ok,t211042_ok,t211043_ok]
  decide +kernel
def t189930 : CertTree := (.branch false t211038 [(3,t211039),(7,t211040)])
theorem t189930_ok : checkTreeNode 11 72 13 [1,3,8,0,6,9,10,0,2,5] [] [] t189930 = true := by
  dsimp only [t189930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211038_ok,t211039_ok,t211040_ok]
  decide +kernel
def t189929 : CertTree := (.branch false t211035 [(5,t211036),(7,t211037)])
theorem t189929_ok : checkTreeNode 11 72 13 [1,3,8,9,6,0,10,0,2,5] [] [] t189929 = true := by
  dsimp only [t189929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211035_ok,t211036_ok,t211037_ok]
  decide +kernel
def t160103 : CertTree := (.conflictDup 4 6 6 8)
theorem t160103_ok : checkTreeNode 11 72 12 [1,3,0,0,6,11,9,8,2,5] [] [] t160103 = true := by
  decide +kernel
def t160102 : CertTree := (.conflictDup 3 5 6 8)
theorem t160102_ok : checkTreeNode 11 72 12 [1,3,0,11,6,0,9,8,2,5] [] [] t160102 = true := by
  decide +kernel
def t160101 : CertTree := (.conflictDup 0 3 7 10)
theorem t160101_ok : checkTreeNode 11 72 12 [1,3,11,0,6,0,9,8,2,5] [] [] t160101 = true := by
  decide +kernel
def t160100 : CertTree := (.dual 10000 [(455,p 0x98c628d24418820c2),(227,p 0x88c628d24418820c2),(454,p 0x88c628d24418818c2),(1591,p 0x34631458e18c4),(228,p 0x34631448e18c4),(227,p 0x63182108)] [])
theorem t160100_ok : checkTreeNode 11 72 12 [1,3,0,0,6,0,9,8,2,5] [11] [] t160100 = true := by
  decide +kernel
def t160099 : CertTree := (.branch false t189969 [(3,t189970),(5,t189971)])
theorem t160099_ok : checkTreeNode 11 72 12 [1,3,10,0,6,0,8,9,2,5] [] [] t160099 = true := by
  dsimp only [t160099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189969_ok,t189970_ok,t189971_ok]
  decide +kernel
def t160098 : CertTree := (.branch false t189967 [(2,t189968)])
theorem t160098_ok : checkTreeNode 11 72 12 [1,3,0,10,6,9,8,11,2,5] [] [] t160098 = true := by
  dsimp only [t160098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189967_ok,t189968_ok]
  decide +kernel
def t160097 : CertTree := (.conflictDup 0 3 4 6)
theorem t160097_ok : checkTreeNode 11 72 12 [1,3,11,10,6,9,8,0,2,5] [] [] t160097 = true := by
  decide +kernel
def t160096 : CertTree := (.branch false t189964 [(2,t189965),(7,t189966)])
theorem t160096_ok : checkTreeNode 11 72 12 [1,3,0,10,6,9,8,0,2,5] [11] [] t160096 = true := by
  dsimp only [t160096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189964_ok,t189965_ok,t189966_ok]
  decide +kernel
def t160095 : CertTree := (.conflictDup 1 3 7 9)
theorem t160095_ok : checkTreeNode 11 72 12 [1,3,10,0,6,9,8,11,2,5] [] [] t160095 = true := by
  decide +kernel
def t160094 : CertTree := (.conflictDup 3 5 5 7)
theorem t160094_ok : checkTreeNode 11 72 12 [1,3,10,11,6,9,8,0,2,5] [] [] t160094 = true := by
  decide +kernel
def t160093 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t160093_ok : checkTreeNode 11 72 12 [1,3,10,0,6,9,8,0,2,5] [11] [] t160093 = true := by
  decide +kernel
def t160092 : CertTree := (.conflictDup 4 6 7 10)
theorem t160092_ok : checkTreeNode 11 72 12 [1,3,0,9,6,11,8,10,2,5] [] [] t160092 = true := by
  decide +kernel
def t160091 : CertTree := (.conflictDup 2 4 6 9)
theorem t160091_ok : checkTreeNode 11 72 12 [1,3,11,9,6,0,8,10,2,5] [] [] t160091 = true := by
  decide +kernel
def t160090 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t160090_ok : checkTreeNode 11 72 12 [1,3,0,9,6,0,8,10,2,5] [11] [] t160090 = true := by
  decide +kernel
def t160089 : CertTree := (.conflictDup 5 7 7 10)
theorem t160089_ok : checkTreeNode 11 72 12 [1,3,0,9,6,10,8,11,2,5] [] [] t160089 = true := by
  decide +kernel
def t160088 : CertTree := (.conflictDup 0 4 4 7)
theorem t160088_ok : checkTreeNode 11 72 12 [1,3,11,9,6,10,8,0,2,5] [] [] t160088 = true := by
  decide +kernel
def t160087 : CertTree := (.branch false t189961 [(2,t189962),(7,t189963)])
theorem t160087_ok : checkTreeNode 11 72 12 [1,3,0,9,6,10,8,0,2,5] [11] [] t160087 = true := by
  dsimp only [t160087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189961_ok,t189962_ok,t189963_ok]
  decide +kernel
def t160086 : CertTree := (.conflictDup 1 3 7 9)
theorem t160086_ok : checkTreeNode 11 72 12 [1,3,10,9,6,0,8,11,2,5] [] [] t160086 = true := by
  decide +kernel
def t160085 : CertTree := (.conflictDup 2 4 5 7)
theorem t160085_ok : checkTreeNode 11 72 12 [1,3,10,9,6,11,8,0,2,5] [] [] t160085 = true := by
  decide +kernel
def t160084 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t160084_ok : checkTreeNode 11 72 12 [1,3,10,9,6,0,8,0,2,5] [11] [] t160084 = true := by
  decide +kernel
def t160083 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t160083_ok : checkTreeNode 11 72 12 [1,3,0,9,6,0,8,11,2,5] [10] [] t160083 = true := by
  decide +kernel
def t160082 : CertTree := (.branch false t189958 [(2,t189959),(7,t189960)])
theorem t160082_ok : checkTreeNode 11 72 12 [1,3,0,9,6,11,8,0,2,5] [10] [] t160082 = true := by
  dsimp only [t160082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189958_ok,t189959_ok,t189960_ok]
  decide +kernel
def t160081 : CertTree := (.conflictDup 0 3 3 5)
theorem t160081_ok : checkTreeNode 11 72 12 [1,3,11,9,6,0,8,0,2,5] [10] [] t160081 = true := by
  decide +kernel
def t160080 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t160080_ok : checkTreeNode 11 72 12 [1,3,0,9,6,0,8,0,2,5] [11,10] [] t160080 = true := by
  decide +kernel
def t160079 : CertTree := (.conflictDup 5 7 7 10)
theorem t160079_ok : checkTreeNode 11 72 12 [1,3,9,0,6,10,8,11,2,5] [] [] t160079 = true := by
  decide +kernel
def t160078 : CertTree := (.conflictDup 0 4 4 7)
theorem t160078_ok : checkTreeNode 11 72 12 [1,3,9,11,6,10,8,0,2,5] [] [] t160078 = true := by
  decide +kernel
def t160077 : CertTree := (.dual 2 [(1,p 0x94202908)] [])
theorem t160077_ok : checkTreeNode 11 72 12 [1,3,9,0,6,10,8,0,2,5] [11] [] t160077 = true := by
  decide +kernel
def t160076 : CertTree := (.conflictDup 0 3 7 9)
theorem t160076_ok : checkTreeNode 11 72 12 [1,3,9,10,6,0,8,11,2,5] [] [] t160076 = true := by
  decide +kernel
def t160075 : CertTree := (.conflictDup 2 4 5 7)
theorem t160075_ok : checkTreeNode 11 72 12 [1,3,9,10,6,11,8,0,2,5] [] [] t160075 = true := by
  decide +kernel
def t160074 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t160074_ok : checkTreeNode 11 72 12 [1,3,9,10,6,0,8,0,2,5] [11] [] t160074 = true := by
  decide +kernel
def t160073 : CertTree := (.branch false t189955 [(2,t189956),(3,t189957)])
theorem t160073_ok : checkTreeNode 11 72 12 [1,3,0,0,6,8,10,9,2,5] [] [] t160073 = true := by
  dsimp only [t160073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189955_ok,t189956_ok,t189957_ok]
  decide +kernel
def t160072 : CertTree := (.branch false t189953 [(2,t189954)])
theorem t160072_ok : checkTreeNode 11 72 12 [1,3,0,10,6,8,9,11,2,5] [] [] t160072 = true := by
  dsimp only [t160072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189953_ok,t189954_ok]
  decide +kernel
def t160071 : CertTree := (.conflictDup 1 3 4 6)
theorem t160071_ok : checkTreeNode 11 72 12 [1,3,11,10,6,8,9,0,2,5] [] [] t160071 = true := by
  decide +kernel
def t160070 : CertTree := (.branch false t189950 [(2,t189951),(7,t189952)])
theorem t160070_ok : checkTreeNode 11 72 12 [1,3,0,10,6,8,9,0,2,5] [11] [] t160070 = true := by
  dsimp only [t160070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189950_ok,t189951_ok,t189952_ok]
  decide +kernel
def t160069 : CertTree := (.conflictDup 3 6 6 9)
theorem t160069_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,11,10,2,5] [] [] t160069 = true := by
  decide +kernel
def t160068 : CertTree := (.conflictDup 1 3 4 6)
theorem t160068_ok : checkTreeNode 11 72 12 [1,3,11,9,6,8,0,10,2,5] [] [] t160068 = true := by
  decide +kernel
def t160067 : CertTree := (.dual 4 [(1,p 0x1e39cc1c318818c2),(1,p 0x3c739818c6)] [])
theorem t160067_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,0,10,2,5] [11] [] t160067 = true := by
  decide +kernel
def t160066 : CertTree := (.conflictDup 5 7 7 10)
theorem t160066_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,10,11,2,5] [] [] t160066 = true := by
  decide +kernel
def t160065 : CertTree := (.conflictDup 0 4 4 7)
theorem t160065_ok : checkTreeNode 11 72 12 [1,3,11,9,6,8,10,0,2,5] [] [] t160065 = true := by
  decide +kernel
def t160064 : CertTree := (.branch false t189947 [(2,t189948),(7,t189949)])
theorem t160064_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,10,0,2,5] [11] [] t160064 = true := by
  dsimp only [t160064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189947_ok,t189948_ok,t189949_ok]
  decide +kernel
def t160063 : CertTree := (.conflictDup 5 7 7 10)
theorem t160063_ok : checkTreeNode 11 72 12 [1,3,9,0,6,8,10,11,2,5] [] [] t160063 = true := by
  decide +kernel
def t160062 : CertTree := (.conflictDup 0 4 4 7)
theorem t160062_ok : checkTreeNode 11 72 12 [1,3,9,11,6,8,10,0,2,5] [] [] t160062 = true := by
  decide +kernel
def t160061 : CertTree := (.dual 9 [(1,p 0x29081a2906),(2,p 0xa4202908)] [])
theorem t160061_ok : checkTreeNode 11 72 12 [1,3,9,0,6,8,10,0,2,5] [11] [] t160061 = true := by
  decide +kernel
def t160060 : CertTree := (.conflictDup 0 3 7 9)
theorem t160060_ok : checkTreeNode 11 72 12 [1,3,9,10,6,8,0,11,2,5] [] [] t160060 = true := by
  decide +kernel
def t160059 : CertTree := (.conflictDup 2 4 5 7)
theorem t160059_ok : checkTreeNode 11 72 12 [1,3,9,10,6,8,11,0,2,5] [] [] t160059 = true := by
  decide +kernel
def t160058 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t160058_ok : checkTreeNode 11 72 12 [1,3,9,10,6,8,0,0,2,5] [11] [] t160058 = true := by
  decide +kernel
def t160057 : CertTree := (.branch false t189944 [(2,t189945),(5,t189946)])
theorem t160057_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,10,9,2,5] [] [] t160057 = true := by
  dsimp only [t160057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189944_ok,t189945_ok,t189946_ok]
  decide +kernel
def t160056 : CertTree := (.conflictDup 4 6 7 10)
theorem t160056_ok : checkTreeNode 11 72 12 [1,3,0,8,6,11,9,10,2,5] [] [] t160056 = true := by
  decide +kernel
def t160055 : CertTree := (.conflictDup 2 4 6 8)
theorem t160055_ok : checkTreeNode 11 72 12 [1,3,11,8,6,0,9,10,2,5] [] [] t160055 = true := by
  decide +kernel
def t160054 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t160054_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,9,10,2,5] [11] [] t160054 = true := by
  decide +kernel
def t160053 : CertTree := (.branch false t189942 [(2,t189943)])
theorem t160053_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,9,11,2,5] [] [] t160053 = true := by
  dsimp only [t160053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189942_ok,t189943_ok]
  decide +kernel
def t160052 : CertTree := (.conflictDup 2 4 5 7)
theorem t160052_ok : checkTreeNode 11 72 12 [1,3,11,8,6,10,9,0,2,5] [] [] t160052 = true := by
  decide +kernel
def t160051 : CertTree := (.branch false t189939 [(2,t189940),(7,t189941)])
theorem t160051_ok : checkTreeNode 11 72 12 [1,3,0,8,6,10,9,0,2,5] [11] [] t160051 = true := by
  dsimp only [t160051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189939_ok,t189940_ok,t189941_ok]
  decide +kernel
def t160050 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t160050_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,9,11,2,5] [10] [] t160050 = true := by
  decide +kernel
def t160049 : CertTree := (.branch false t189936 [(2,t189937),(7,t189938)])
theorem t160049_ok : checkTreeNode 11 72 12 [1,3,0,8,6,11,9,0,2,5] [10] [] t160049 = true := by
  dsimp only [t160049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189936_ok,t189937_ok,t189938_ok]
  decide +kernel
def t160048 : CertTree := (.conflictDup 1 3 3 5)
theorem t160048_ok : checkTreeNode 11 72 12 [1,3,11,8,6,0,9,0,2,5] [10] [] t160048 = true := by
  decide +kernel
def t160047 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t160047_ok : checkTreeNode 11 72 12 [1,3,0,8,6,0,9,0,2,5] [11,10] [] t160047 = true := by
  decide +kernel
def t160046 : CertTree := (.conflictDup 3 6 6 9)
theorem t160046_ok : checkTreeNode 11 72 12 [1,3,0,8,6,9,11,10,2,5] [] [] t160046 = true := by
  decide +kernel
def t160045 : CertTree := (.conflictDup 0 3 4 6)
theorem t160045_ok : checkTreeNode 11 72 12 [1,3,11,8,6,9,0,10,2,5] [] [] t160045 = true := by
  decide +kernel
def t160044 : CertTree := (.dual 10000 [(3333,p 0x1e39cc1c318818c2),(3334,p 0x39ce)] [])
theorem t160044_ok : checkTreeNode 11 72 12 [1,3,0,8,6,9,0,10,2,5] [11] [] t160044 = true := by
  decide +kernel
def t160043 : CertTree := (.conflictDup 3 6 6 9)
theorem t160043_ok : checkTreeNode 11 72 12 [1,3,0,8,6,9,10,11,2,5] [] [] t160043 = true := by
  decide +kernel
def t160042 : CertTree := (.conflictDup 2 4 5 7)
theorem t160042_ok : checkTreeNode 11 72 12 [1,3,11,8,6,9,10,0,2,5] [] [] t160042 = true := by
  decide +kernel
def t160041 : CertTree := (.branch false t189933 [(2,t189934),(7,t189935)])
theorem t160041_ok : checkTreeNode 11 72 12 [1,3,0,8,6,9,10,0,2,5] [11] [] t160041 = true := by
  dsimp only [t160041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189933_ok,t189934_ok,t189935_ok]
  decide +kernel
def t160040 : CertTree := (.conflictDup 0 3 7 9)
theorem t160040_ok : checkTreeNode 11 72 12 [1,3,9,8,6,0,10,11,2,5] [] [] t160040 = true := by
  decide +kernel
def t160039 : CertTree := (.conflictDup 0 4 5 7)
theorem t160039_ok : checkTreeNode 11 72 12 [1,3,9,8,6,11,10,0,2,5] [] [] t160039 = true := by
  decide +kernel
def t160038 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t160038_ok : checkTreeNode 11 72 12 [1,3,9,8,6,0,10,0,2,5] [11] [] t160038 = true := by
  decide +kernel
def t160037 : CertTree := (.conflictDup 0 3 7 9)
theorem t160037_ok : checkTreeNode 11 72 12 [1,3,9,8,6,10,0,11,2,5] [] [] t160037 = true := by
  decide +kernel
def t160036 : CertTree := (.conflictDup 0 4 5 7)
theorem t160036_ok : checkTreeNode 11 72 12 [1,3,9,8,6,10,11,0,2,5] [] [] t160036 = true := by
  decide +kernel
def t160035 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t160035_ok : checkTreeNode 11 72 12 [1,3,9,8,6,10,0,0,2,5] [11] [] t160035 = true := by
  decide +kernel
def t160034 : CertTree := (.advance 0 3 t189932)
theorem t160034_ok : checkTreeNode 11 72 12 [1,3,8,0,6,10,9,0,2,5] [] [] t160034 = true := by
  dsimp only [t160034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189932_ok]
  decide +kernel
def t160033 : CertTree := (.advance 0 3 t189931)
theorem t160033_ok : checkTreeNode 11 72 12 [1,3,8,10,6,0,9,0,2,5] [] [] t160033 = true := by
  dsimp only [t160033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189931_ok]
  decide +kernel
def t160032 : CertTree := (.advance 0 3 t189930)
theorem t160032_ok : checkTreeNode 11 72 12 [1,3,8,0,6,9,10,0,2,5] [] [] t160032 = true := by
  dsimp only [t160032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189930_ok]
  decide +kernel
def t160031 : CertTree := (.advance 0 3 t189929)
theorem t160031_ok : checkTreeNode 11 72 12 [1,3,8,9,6,0,10,0,2,5] [] [] t160031 = true := by
  dsimp only [t160031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189929_ok]
  decide +kernel
def t123762 : CertTree := (.branch false t160100 [(2,t160101),(3,t160102),(5,t160103)])
theorem t123762_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,9,8,2,5] [] [] t123762 = true := by
  dsimp only [t123762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160100_ok,t160101_ok,t160102_ok,t160103_ok]
  decide +kernel
def t123761 : CertTree := (.conflictDup 4 6 7 10)
theorem t123761_ok : checkTreeNode 11 72 11 [1,3,0,0,6,10,8,9,2,5] [] [] t123761 = true := by
  decide +kernel
def t123760 : CertTree := (.conflictDup 3 5 7 10)
theorem t123760_ok : checkTreeNode 11 72 11 [1,3,0,10,6,0,8,9,2,5] [] [] t123760 = true := by
  decide +kernel
def t123759 : CertTree := (.advance 7 9 t160099)
theorem t123759_ok : checkTreeNode 11 72 11 [1,3,10,0,6,0,8,9,2,5] [] [] t123759 = true := by
  dsimp only [t123759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160099_ok]
  decide +kernel
def t123758 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t123758_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,8,9,2,5] [10] [] t123758 = true := by
  decide +kernel
def t123757 : CertTree := (.conflictDup 5 7 7 10)
theorem t123757_ok : checkTreeNode 11 72 11 [1,3,0,0,6,9,8,10,2,5] [] [] t123757 = true := by
  decide +kernel
def t123756 : CertTree := (.branch false t160096 [(2,t160097),(7,t160098)])
theorem t123756_ok : checkTreeNode 11 72 11 [1,3,0,10,6,9,8,0,2,5] [] [] t123756 = true := by
  dsimp only [t123756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160096_ok,t160097_ok,t160098_ok]
  decide +kernel
def t123755 : CertTree := (.branch false t160093 [(3,t160094),(7,t160095)])
theorem t123755_ok : checkTreeNode 11 72 11 [1,3,10,0,6,9,8,0,2,5] [] [] t123755 = true := by
  dsimp only [t123755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160093_ok,t160094_ok,t160095_ok]
  decide +kernel
def t123754 : CertTree := (.dual 3 [(1,p 0x14840b1c318818c2)] [])
theorem t123754_ok : checkTreeNode 11 72 11 [1,3,0,0,6,9,8,0,2,5] [10] [] t123754 = true := by
  decide +kernel
def t123753 : CertTree := (.branch false t160090 [(2,t160091),(5,t160092)])
theorem t123753_ok : checkTreeNode 11 72 11 [1,3,0,9,6,0,8,10,2,5] [] [] t123753 = true := by
  dsimp only [t123753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160090_ok,t160091_ok,t160092_ok]
  decide +kernel
def t123752 : CertTree := (.branch false t160087 [(2,t160088),(7,t160089)])
theorem t123752_ok : checkTreeNode 11 72 11 [1,3,0,9,6,10,8,0,2,5] [] [] t123752 = true := by
  dsimp only [t123752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160087_ok,t160088_ok,t160089_ok]
  decide +kernel
def t123751 : CertTree := (.branch false t160084 [(5,t160085),(7,t160086)])
theorem t123751_ok : checkTreeNode 11 72 11 [1,3,10,9,6,0,8,0,2,5] [] [] t123751 = true := by
  dsimp only [t123751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160084_ok,t160085_ok,t160086_ok]
  decide +kernel
def t123750 : CertTree := (.branch false t160080 [(2,t160081),(5,t160082),(7,t160083)])
theorem t123750_ok : checkTreeNode 11 72 11 [1,3,0,9,6,0,8,0,2,5] [10] [] t123750 = true := by
  dsimp only [t123750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160080_ok,t160081_ok,t160082_ok,t160083_ok]
  decide +kernel
def t123749 : CertTree := (.conflictDup 1 3 7 9)
theorem t123749_ok : checkTreeNode 11 72 11 [1,3,9,0,6,0,8,10,2,5] [] [] t123749 = true := by
  decide +kernel
def t123748 : CertTree := (.branch false t160077 [(3,t160078),(7,t160079)])
theorem t123748_ok : checkTreeNode 11 72 11 [1,3,9,0,6,10,8,0,2,5] [] [] t123748 = true := by
  dsimp only [t123748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160077_ok,t160078_ok,t160079_ok]
  decide +kernel
def t123747 : CertTree := (.branch false t160074 [(5,t160075),(7,t160076)])
theorem t123747_ok : checkTreeNode 11 72 11 [1,3,9,10,6,0,8,0,2,5] [] [] t123747 = true := by
  dsimp only [t123747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160074_ok,t160075_ok,t160076_ok]
  decide +kernel
def t123746 : CertTree := (.dual 6 [(1,p 0x2a520e3c731458a41842082102)] [])
theorem t123746_ok : checkTreeNode 11 72 11 [1,3,9,0,6,0,8,0,2,5] [10] [] t123746 = true := by
  decide +kernel
def t123745 : CertTree := (.advance 7 9 t160073)
theorem t123745_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,10,9,2,5] [] [] t123745 = true := by
  dsimp only [t123745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160073_ok]
  decide +kernel
def t123744 : CertTree := (.conflictDup 3 5 7 10)
theorem t123744_ok : checkTreeNode 11 72 11 [1,3,0,10,6,8,0,9,2,5] [] [] t123744 = true := by
  decide +kernel
def t123743 : CertTree := (.conflictDup 0 3 4 6)
theorem t123743_ok : checkTreeNode 11 72 11 [1,3,10,0,6,8,0,9,2,5] [] [] t123743 = true := by
  decide +kernel
def t123742 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t123742_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,0,9,2,5] [10] [] t123742 = true := by
  decide +kernel
def t123741 : CertTree := (.conflictDup 5 7 7 10)
theorem t123741_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,9,10,2,5] [] [] t123741 = true := by
  decide +kernel
def t123740 : CertTree := (.branch false t160070 [(2,t160071),(7,t160072)])
theorem t123740_ok : checkTreeNode 11 72 11 [1,3,0,10,6,8,9,0,2,5] [] [] t123740 = true := by
  dsimp only [t123740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160070_ok,t160071_ok,t160072_ok]
  decide +kernel
def t123739 : CertTree := (.conflictDup 0 3 4 6)
theorem t123739_ok : checkTreeNode 11 72 11 [1,3,10,0,6,8,9,0,2,5] [] [] t123739 = true := by
  decide +kernel
def t123738 : CertTree := (.dual 3 [(1,p 0x14840b1c318818c2)] [])
theorem t123738_ok : checkTreeNode 11 72 11 [1,3,0,0,6,8,9,0,2,5] [10] [] t123738 = true := by
  decide +kernel
def t123737 : CertTree := (.branch false t160067 [(2,t160068),(6,t160069)])
theorem t123737_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,0,10,2,5] [] [] t123737 = true := by
  dsimp only [t123737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160067_ok,t160068_ok,t160069_ok]
  decide +kernel
def t123736 : CertTree := (.branch false t160064 [(2,t160065),(7,t160066)])
theorem t123736_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,10,0,2,5] [] [] t123736 = true := by
  dsimp only [t123736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160064_ok,t160065_ok,t160066_ok]
  decide +kernel
def t123735 : CertTree := (.conflictDup 0 3 4 6)
theorem t123735_ok : checkTreeNode 11 72 11 [1,3,10,9,6,8,0,0,2,5] [] [] t123735 = true := by
  decide +kernel
def t123734 : CertTree := (.dual 3 [(1,p 0xa9e39cc1c318818c2)] [])
theorem t123734_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,0,0,2,5] [10] [] t123734 = true := by
  decide +kernel
def t123733 : CertTree := (.conflictDup 1 3 7 9)
theorem t123733_ok : checkTreeNode 11 72 11 [1,3,9,0,6,8,0,10,2,5] [] [] t123733 = true := by
  decide +kernel
def t123732 : CertTree := (.branch false t160061 [(3,t160062),(7,t160063)])
theorem t123732_ok : checkTreeNode 11 72 11 [1,3,9,0,6,8,10,0,2,5] [] [] t123732 = true := by
  dsimp only [t123732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160061_ok,t160062_ok,t160063_ok]
  decide +kernel
def t123731 : CertTree := (.branch false t160058 [(6,t160059),(7,t160060)])
theorem t123731_ok : checkTreeNode 11 72 11 [1,3,9,10,6,8,0,0,2,5] [] [] t123731 = true := by
  dsimp only [t123731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160058_ok,t160059_ok,t160060_ok]
  decide +kernel
def t123730 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t123730_ok : checkTreeNode 11 72 11 [1,3,9,0,6,8,0,0,2,5] [10] [] t123730 = true := by
  decide +kernel
def t123729 : CertTree := (.advance 7 9 t160057)
theorem t123729_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,10,9,2,5] [] [] t123729 = true := by
  dsimp only [t123729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160057_ok]
  decide +kernel
def t123728 : CertTree := (.conflictDup 4 6 7 10)
theorem t123728_ok : checkTreeNode 11 72 11 [1,3,0,8,6,10,0,9,2,5] [] [] t123728 = true := by
  decide +kernel
def t123727 : CertTree := (.conflictDup 0 3 3 5)
theorem t123727_ok : checkTreeNode 11 72 11 [1,3,10,8,6,0,0,9,2,5] [] [] t123727 = true := by
  decide +kernel
def t123726 : CertTree := (.dual 8 [(1,p 0x1544731431882c418820c2),(1,p 0xf34631418c6)] [])
theorem t123726_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,0,9,2,5] [10] [] t123726 = true := by
  decide +kernel
def t123725 : CertTree := (.branch false t160054 [(2,t160055),(5,t160056)])
theorem t123725_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,9,10,2,5] [] [] t123725 = true := by
  dsimp only [t123725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160054_ok,t160055_ok,t160056_ok]
  decide +kernel
def t123724 : CertTree := (.branch false t160051 [(2,t160052),(7,t160053)])
theorem t123724_ok : checkTreeNode 11 72 11 [1,3,0,8,6,10,9,0,2,5] [] [] t123724 = true := by
  dsimp only [t123724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160051_ok,t160052_ok,t160053_ok]
  decide +kernel
def t123723 : CertTree := (.conflictDup 0 3 3 5)
theorem t123723_ok : checkTreeNode 11 72 11 [1,3,10,8,6,0,9,0,2,5] [] [] t123723 = true := by
  decide +kernel
def t123722 : CertTree := (.branch false t160047 [(2,t160048),(5,t160049),(7,t160050)])
theorem t123722_ok : checkTreeNode 11 72 11 [1,3,0,8,6,0,9,0,2,5] [10] [] t123722 = true := by
  dsimp only [t123722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160047_ok,t160048_ok,t160049_ok,t160050_ok]
  decide +kernel
def t123721 : CertTree := (.branch false t160044 [(2,t160045),(6,t160046)])
theorem t123721_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,0,10,2,5] [] [] t123721 = true := by
  dsimp only [t123721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160044_ok,t160045_ok,t160046_ok]
  decide +kernel
def t123720 : CertTree := (.branch false t160041 [(2,t160042),(7,t160043)])
theorem t123720_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,10,0,2,5] [] [] t123720 = true := by
  dsimp only [t123720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160041_ok,t160042_ok,t160043_ok]
  decide +kernel
def t123719 : CertTree := (.conflictDup 0 3 3 5)
theorem t123719_ok : checkTreeNode 11 72 11 [1,3,10,8,6,9,0,0,2,5] [] [] t123719 = true := by
  decide +kernel
def t123718 : CertTree := (.dual 3 [(1,p 0xa9e39cc1c318818c2)] [])
theorem t123718_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,0,0,2,5] [10] [] t123718 = true := by
  decide +kernel
def t123717 : CertTree := (.conflictDup 2 4 7 10)
theorem t123717_ok : checkTreeNode 11 72 11 [1,3,9,8,6,0,0,10,2,5] [] [] t123717 = true := by
  decide +kernel
def t123716 : CertTree := (.branch false t160038 [(5,t160039),(7,t160040)])
theorem t123716_ok : checkTreeNode 11 72 11 [1,3,9,8,6,0,10,0,2,5] [] [] t123716 = true := by
  dsimp only [t123716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160038_ok,t160039_ok,t160040_ok]
  decide +kernel
def t123715 : CertTree := (.branch false t160035 [(6,t160036),(7,t160037)])
theorem t123715_ok : checkTreeNode 11 72 11 [1,3,9,8,6,10,0,0,2,5] [] [] t123715 = true := by
  dsimp only [t123715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160035_ok,t160036_ok,t160037_ok]
  decide +kernel
def t123714 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t123714_ok : checkTreeNode 11 72 11 [1,3,9,8,6,0,0,0,2,5] [10] [] t123714 = true := by
  decide +kernel
def t123713 : CertTree := (.conflictDup 0 3 7 9)
theorem t123713_ok : checkTreeNode 11 72 11 [1,3,8,0,6,0,9,10,2,5] [] [] t123713 = true := by
  decide +kernel
def t123712 : CertTree := (.advance 1 3 t160034)
theorem t123712_ok : checkTreeNode 11 72 11 [1,3,8,0,6,10,9,0,2,5] [] [] t123712 = true := by
  dsimp only [t123712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160034_ok]
  decide +kernel
def t123711 : CertTree := (.advance 1 3 t160033)
theorem t123711_ok : checkTreeNode 11 72 11 [1,3,8,10,6,0,9,0,2,5] [] [] t123711 = true := by
  dsimp only [t123711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160033_ok]
  decide +kernel
def t123710 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t123710_ok : checkTreeNode 11 72 11 [1,3,8,0,6,0,9,0,2,5] [10] [] t123710 = true := by
  decide +kernel
def t123709 : CertTree := (.conflictDup 0 3 7 9)
theorem t123709_ok : checkTreeNode 11 72 11 [1,3,8,0,6,9,0,10,2,5] [] [] t123709 = true := by
  decide +kernel
def t123708 : CertTree := (.advance 1 3 t160032)
theorem t123708_ok : checkTreeNode 11 72 11 [1,3,8,0,6,9,10,0,2,5] [] [] t123708 = true := by
  dsimp only [t123708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160032_ok]
  decide +kernel
def t123707 : CertTree := (.dual 2 [(1,p 0x2639ce),(1,p 0x39ce)] [])
theorem t123707_ok : checkTreeNode 11 72 11 [1,3,8,10,6,9,0,0,2,5] [] [] t123707 = true := by
  decide +kernel
def t123706 : CertTree := (.dual 2 [(1,p 0x2639ce),(1,p 0x39ce)] [])
theorem t123706_ok : checkTreeNode 11 72 11 [1,3,8,0,6,9,0,0,2,5] [10] [] t123706 = true := by
  decide +kernel
def t123705 : CertTree := (.conflictDup 2 4 7 10)
theorem t123705_ok : checkTreeNode 11 72 11 [1,3,8,9,6,0,0,10,2,5] [] [] t123705 = true := by
  decide +kernel
def t123704 : CertTree := (.advance 1 3 t160031)
theorem t123704_ok : checkTreeNode 11 72 11 [1,3,8,9,6,0,10,0,2,5] [] [] t123704 = true := by
  dsimp only [t123704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160031_ok]
  decide +kernel
def t123703 : CertTree := (.dual 2 [(1,p 0x2639ce),(1,p 0x39ce)] [])
theorem t123703_ok : checkTreeNode 11 72 11 [1,3,8,9,6,10,0,0,2,5] [] [] t123703 = true := by
  decide +kernel
def t123702 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t123702_ok : checkTreeNode 11 72 11 [1,3,8,9,6,0,0,0,2,5] [10] [] t123702 = true := by
  decide +kernel
def t84940 : CertTree := (.advance 7 9 t123762)
theorem t84940_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,9,8,2,5] [] [] t84940 = true := by
  dsimp only [t84940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123762_ok]
  decide +kernel
def t84939 : CertTree := (.conflictDup 4 6 7 10)
theorem t84939_ok : checkTreeNode 11 72 10 [1,3,0,0,6,9,0,8,2,5] [] [] t84939 = true := by
  decide +kernel
def t84938 : CertTree := (.conflictDup 3 5 7 10)
theorem t84938_ok : checkTreeNode 11 72 10 [1,3,0,9,6,0,0,8,2,5] [] [] t84938 = true := by
  decide +kernel
def t84937 : CertTree := (.dual 4 [(1,p 0x113463142908),(1,p 0xf3463142908)] [])
theorem t84937_ok : checkTreeNode 11 72 10 [1,3,9,0,6,0,0,8,2,5] [] [] t84937 = true := by
  decide +kernel
def t84936 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x3cd18c51618c6)] [])
theorem t84936_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,0,8,2,5] [9] [] t84936 = true := by
  decide +kernel
def t84935 : CertTree := (.branch false t123758 [(2,t123759),(3,t123760),(5,t123761)])
theorem t84935_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,8,9,2,5] [] [] t84935 = true := by
  dsimp only [t84935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123758_ok,t123759_ok,t123760_ok,t123761_ok]
  decide +kernel
def t84934 : CertTree := (.branch false t123754 [(2,t123755),(3,t123756),(7,t123757)])
theorem t84934_ok : checkTreeNode 11 72 10 [1,3,0,0,6,9,8,0,2,5] [] [] t84934 = true := by
  dsimp only [t84934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123754_ok,t123755_ok,t123756_ok,t123757_ok]
  decide +kernel
def t84933 : CertTree := (.branch false t123750 [(2,t123751),(5,t123752),(7,t123753)])
theorem t84933_ok : checkTreeNode 11 72 10 [1,3,0,9,6,0,8,0,2,5] [] [] t84933 = true := by
  dsimp only [t84933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123750_ok,t123751_ok,t123752_ok,t123753_ok]
  decide +kernel
def t84932 : CertTree := (.branch false t123746 [(3,t123747),(5,t123748),(7,t123749)])
theorem t84932_ok : checkTreeNode 11 72 10 [1,3,9,0,6,0,8,0,2,5] [] [] t84932 = true := by
  dsimp only [t84932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123746_ok,t123747_ok,t123748_ok,t123749_ok]
  decide +kernel
def t84931 : CertTree := (.dual 3 [(1,p 0xa42078c628b1c318818c2)] [])
theorem t84931_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,8,0,2,5] [9] [] t84931 = true := by
  decide +kernel
def t84930 : CertTree := (.branch false t123742 [(2,t123743),(3,t123744),(6,t123745)])
theorem t84930_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,0,9,2,5] [] [] t84930 = true := by
  dsimp only [t84930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123742_ok,t123743_ok,t123744_ok,t123745_ok]
  decide +kernel
def t84929 : CertTree := (.branch false t123738 [(2,t123739),(3,t123740),(7,t123741)])
theorem t84929_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,9,0,2,5] [] [] t84929 = true := by
  dsimp only [t84929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123738_ok,t123739_ok,t123740_ok,t123741_ok]
  decide +kernel
def t84928 : CertTree := (.branch false t123734 [(2,t123735),(6,t123736),(7,t123737)])
theorem t84928_ok : checkTreeNode 11 72 10 [1,3,0,9,6,8,0,0,2,5] [] [] t84928 = true := by
  dsimp only [t84928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123734_ok,t123735_ok,t123736_ok,t123737_ok]
  decide +kernel
def t84927 : CertTree := (.branch false t123730 [(3,t123731),(6,t123732),(7,t123733)])
theorem t84927_ok : checkTreeNode 11 72 10 [1,3,9,0,6,8,0,0,2,5] [] [] t84927 = true := by
  dsimp only [t84927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123730_ok,t123731_ok,t123732_ok,t123733_ok]
  decide +kernel
def t84926 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t84926_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,0,0,2,5] [9] [] t84926 = true := by
  decide +kernel
def t84925 : CertTree := (.branch false t123726 [(2,t123727),(5,t123728),(6,t123729)])
theorem t84925_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,0,9,2,5] [] [] t84925 = true := by
  dsimp only [t84925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123726_ok,t123727_ok,t123728_ok,t123729_ok]
  decide +kernel
def t84924 : CertTree := (.branch false t123722 [(2,t123723),(5,t123724),(7,t123725)])
theorem t84924_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,9,0,2,5] [] [] t84924 = true := by
  dsimp only [t84924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123722_ok,t123723_ok,t123724_ok,t123725_ok]
  decide +kernel
def t84923 : CertTree := (.branch false t123718 [(2,t123719),(6,t123720),(7,t123721)])
theorem t84923_ok : checkTreeNode 11 72 10 [1,3,0,8,6,9,0,0,2,5] [] [] t84923 = true := by
  dsimp only [t84923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123718_ok,t123719_ok,t123720_ok,t123721_ok]
  decide +kernel
def t84922 : CertTree := (.branch false t123714 [(5,t123715),(6,t123716),(7,t123717)])
theorem t84922_ok : checkTreeNode 11 72 10 [1,3,9,8,6,0,0,0,2,5] [] [] t84922 = true := by
  dsimp only [t84922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123714_ok,t123715_ok,t123716_ok,t123717_ok]
  decide +kernel
def t84921 : CertTree := (.dual 10002 [(1429,p 0x5533c6314318824418820c2),(1428,p 0x133c631818c6),(2857,p 0x1e318c)] [])
theorem t84921_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,0,0,2,5] [9] [] t84921 = true := by
  decide +kernel
def t84920 : CertTree := (.conflictDup 1 3 7 9)
theorem t84920_ok : checkTreeNode 11 72 10 [1,3,8,0,6,0,0,9,2,5] [] [] t84920 = true := by
  decide +kernel
def t84919 : CertTree := (.branch false t123710 [(3,t123711),(5,t123712),(7,t123713)])
theorem t84919_ok : checkTreeNode 11 72 10 [1,3,8,0,6,0,9,0,2,5] [] [] t84919 = true := by
  dsimp only [t84919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123710_ok,t123711_ok,t123712_ok,t123713_ok]
  decide +kernel
def t84918 : CertTree := (.branch false t123706 [(3,t123707),(6,t123708),(7,t123709)])
theorem t84918_ok : checkTreeNode 11 72 10 [1,3,8,0,6,9,0,0,2,5] [] [] t84918 = true := by
  dsimp only [t84918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123706_ok,t123707_ok,t123708_ok,t123709_ok]
  decide +kernel
def t84917 : CertTree := (.branch false t123702 [(5,t123703),(6,t123704),(7,t123705)])
theorem t84917_ok : checkTreeNode 11 72 10 [1,3,8,9,6,0,0,0,2,5] [] [] t84917 = true := by
  dsimp only [t84917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123702_ok,t123703_ok,t123704_ok,t123705_ok]
  decide +kernel
def t84916 : CertTree := (.dual 5 [(1,p 0x153cf18c5162106),(1,p 0x4cf3463142908)] [])
theorem t84916_ok : checkTreeNode 11 72 10 [1,3,8,0,6,0,0,0,2,5] [9] [] t84916 = true := by
  decide +kernel
def t50776 : CertTree := (.branch false t84936 [(2,t84937),(3,t84938),(5,t84939),(6,t84940)])
theorem t50776_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,0,8,2,5] [] [] t50776 = true := by
  dsimp only [t50776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84936_ok,t84937_ok,t84938_ok,t84939_ok,t84940_ok]
  decide +kernel
def t50775 : CertTree := (.branch false t84931 [(2,t84932),(3,t84933),(5,t84934),(7,t84935)])
theorem t50775_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,8,0,2,5] [] [] t50775 = true := by
  dsimp only [t50775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84931_ok,t84932_ok,t84933_ok,t84934_ok,t84935_ok]
  decide +kernel
def t50774 : CertTree := (.branch false t84926 [(2,t84927),(3,t84928),(6,t84929),(7,t84930)])
theorem t50774_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,0,0,2,5] [] [] t50774 = true := by
  dsimp only [t50774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84926_ok,t84927_ok,t84928_ok,t84929_ok,t84930_ok]
  decide +kernel
def t50773 : CertTree := (.branch false t84921 [(2,t84922),(5,t84923),(6,t84924),(7,t84925)])
theorem t50773_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,0,0,2,5] [] [] t50773 = true := by
  dsimp only [t50773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84921_ok,t84922_ok,t84923_ok,t84924_ok,t84925_ok]
  decide +kernel
def t50772 : CertTree := (.branch false t84916 [(3,t84917),(5,t84918),(6,t84919),(7,t84920)])
theorem t50772_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,0,0,2,5] [] [] t50772 = true := by
  dsimp only [t50772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84916_ok,t84917_ok,t84918_ok,t84919_ok,t84920_ok]
  decide +kernel
def t50771 : CertTree := (.dual 3 [(1,p 0xa9e78c628b1c318818c2)] [])
theorem t50771_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,0,0,2,5] [8] [] t50771 = true := by
  decide +kernel
def t25999 : CertTree := (.branch false t50771 [(2,t50772),(3,t50773),(5,t50774),(6,t50775),(7,t50776)])
theorem t25999_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,0,0,2,5] [] [] t25999 = true := by
  dsimp only [t25999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50771_ok,t50772_ok,t50773_ok,t50774_ok,t50775_ok,t50776_ok]
  decide +kernel
def t10543 : CertTree := (.advance 8 10 t25999)
theorem t10543_ok : checkTreeNode 11 72 7 [1,3,0,0,6,0,0,0,2,5] [] [] t10543 = true := by
  dsimp only [t10543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25999_ok]
  decide +kernel
end Pure11L72
