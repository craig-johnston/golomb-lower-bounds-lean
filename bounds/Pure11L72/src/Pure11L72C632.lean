import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228479 : CertTree := (.conflictDup 0 3 7 10)
theorem t228479_ok : checkTreeNode 11 72 17 [1,2,16,8,7,6,12,10,4,5] [11] [] t228479 = true := by
  decide +kernel
def t228478 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228478_ok : checkTreeNode 11 72 17 [1,2,0,8,7,6,12,10,4,5] [16,11] [] t228478 = true := by
  decide +kernel
def t225855 : CertTree := (.branch false t228478 [(2,t228479)])
theorem t225855_ok : checkTreeNode 11 72 16 [1,2,0,8,7,6,12,10,4,5] [11] [] t225855 = true := by
  dsimp only [t225855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228478_ok,t228479_ok]
  decide +kernel
def t220412 : CertTree := (.advance 3 5 t225855)
theorem t220412_ok : checkTreeNode 11 72 15 [1,2,0,8,7,6,12,10,4,5] [11] [] t220412 = true := by
  dsimp only [t220412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225855_ok]
  decide +kernel
def t207878 : CertTree := (.conflictDup 0 3 6 8)
theorem t207878_ok : checkTreeNode 11 72 14 [1,2,13,8,7,11,6,10,4,5] [12] [] t207878 = true := by
  decide +kernel
def t207877 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207877_ok : checkTreeNode 11 72 14 [1,2,0,8,7,11,6,10,4,5] [13,12] [] t207877 = true := by
  decide +kernel
def t207876 : CertTree := (.conflictDup 0 3 7 10)
theorem t207876_ok : checkTreeNode 11 72 14 [1,2,13,10,12,6,8,7,4,5] [] [] t207876 = true := by
  decide +kernel
def t207875 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207875_ok : checkTreeNode 11 72 14 [1,2,0,10,12,6,8,7,4,5] [13] [] t207875 = true := by
  decide +kernel
def t207874 : CertTree := (.advance 7 9 t220412)
theorem t207874_ok : checkTreeNode 11 72 14 [1,2,0,8,7,6,12,10,4,5] [11] [] t207874 = true := by
  dsimp only [t207874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220412_ok]
  decide +kernel
def t183988 : CertTree := (.conflictDup 3 5 6 10)
theorem t183988_ok : checkTreeNode 11 72 13 [1,2,0,10,12,8,6,7,4,5] [] [] t183988 = true := by
  decide +kernel
def t183987 : CertTree := (.conflictDup 2 4 6 10)
theorem t183987_ok : checkTreeNode 11 72 13 [1,2,12,10,0,8,6,7,4,5] [] [] t183987 = true := by
  decide +kernel
def t183986 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183986_ok : checkTreeNode 11 72 13 [1,2,0,10,0,8,6,7,4,5] [12] [] t183986 = true := by
  decide +kernel
def t183985 : CertTree := (.conflictDup 3 5 5 7)
theorem t183985_ok : checkTreeNode 11 72 13 [1,2,0,10,8,12,6,7,4,5] [] [] t183985 = true := by
  decide +kernel
def t183984 : CertTree := (.conflictDup 2 4 6 10)
theorem t183984_ok : checkTreeNode 11 72 13 [1,2,12,10,8,0,6,7,4,5] [] [] t183984 = true := by
  decide +kernel
def t183983 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183983_ok : checkTreeNode 11 72 13 [1,2,0,10,8,0,6,7,4,5] [12] [] t183983 = true := by
  decide +kernel
def t183982 : CertTree := (.conflictDup 4 6 6 10)
theorem t183982_ok : checkTreeNode 11 72 13 [1,2,0,8,10,12,6,7,4,5] [] [] t183982 = true := by
  decide +kernel
def t183981 : CertTree := (.conflictDup 1 4 6 10)
theorem t183981_ok : checkTreeNode 11 72 13 [1,2,12,8,10,0,6,7,4,5] [] [] t183981 = true := by
  decide +kernel
def t183980 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183980_ok : checkTreeNode 11 72 13 [1,2,0,8,10,0,6,7,4,5] [12] [] t183980 = true := by
  decide +kernel
def t183979 : CertTree := (.conflictDup 4 7 7 10)
theorem t183979_ok : checkTreeNode 11 72 13 [1,2,0,10,8,7,6,12,4,5] [11] [] t183979 = true := by
  decide +kernel
def t183978 : CertTree := (.conflictDup 0 3 4 6)
theorem t183978_ok : checkTreeNode 11 72 13 [1,2,12,10,8,7,6,0,4,5] [11] [] t183978 = true := by
  decide +kernel
def t183977 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183977_ok : checkTreeNode 11 72 13 [1,2,0,10,8,7,6,0,4,5] [12,11] [] t183977 = true := by
  decide +kernel
def t183976 : CertTree := (.conflictDup 3 5 6 8)
theorem t183976_ok : checkTreeNode 11 72 13 [1,2,0,8,10,7,6,12,4,5] [11] [] t183976 = true := by
  decide +kernel
def t183975 : CertTree := (.conflictDup 0 4 4 7)
theorem t183975_ok : checkTreeNode 11 72 13 [1,2,12,8,10,7,6,0,4,5] [11] [] t183975 = true := by
  decide +kernel
def t183974 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183974_ok : checkTreeNode 11 72 13 [1,2,0,8,10,7,6,0,4,5] [12,11] [] t183974 = true := by
  decide +kernel
def t183973 : CertTree := (.conflictDup 4 7 7 10)
theorem t183973_ok : checkTreeNode 11 72 13 [1,2,0,10,7,8,6,12,4,5] [11] [] t183973 = true := by
  decide +kernel
def t183972 : CertTree := (.conflictDup 1 3 5 7)
theorem t183972_ok : checkTreeNode 11 72 13 [1,2,12,10,7,8,6,0,4,5] [11] [] t183972 = true := by
  decide +kernel
def t183971 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183971_ok : checkTreeNode 11 72 13 [1,2,0,10,7,8,6,0,4,5] [12,11] [] t183971 = true := by
  decide +kernel
def t183970 : CertTree := (.conflictDup 1 3 7 9)
theorem t183970_ok : checkTreeNode 11 72 13 [1,2,12,8,7,11,6,10,4,5] [] [] t183970 = true := by
  decide +kernel
def t183969 : CertTree := (.branch false t207877 [(2,t207878)])
theorem t183969_ok : checkTreeNode 11 72 13 [1,2,0,8,7,11,6,10,4,5] [12] [] t183969 = true := by
  dsimp only [t183969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207877_ok,t207878_ok]
  decide +kernel
def t183968 : CertTree := (.conflictDup 1 4 7 10)
theorem t183968_ok : checkTreeNode 11 72 13 [1,2,11,8,7,10,6,12,4,5] [] [] t183968 = true := by
  decide +kernel
def t183967 : CertTree := (.dual 11 [(1,p 0x54a41c420c),(1,p 0x2a420e)] [])
theorem t183967_ok : checkTreeNode 11 72 13 [1,2,11,8,7,10,6,0,4,5] [12] [] t183967 = true := by
  decide +kernel
def t183966 : CertTree := (.conflictDup 5 7 7 9)
theorem t183966_ok : checkTreeNode 11 72 13 [1,2,0,8,7,10,6,12,4,5] [11] [] t183966 = true := by
  decide +kernel
def t183965 : CertTree := (.conflictDup 0 4 4 7)
theorem t183965_ok : checkTreeNode 11 72 13 [1,2,12,8,7,10,6,0,4,5] [11] [] t183965 = true := by
  decide +kernel
def t183964 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183964_ok : checkTreeNode 11 72 13 [1,2,0,8,7,10,6,0,4,5] [12,11] [] t183964 = true := by
  decide +kernel
def t183963 : CertTree := (.conflictDup 4 6 6 8)
theorem t183963_ok : checkTreeNode 11 72 13 [1,2,0,8,7,11,6,12,4,5] [10] [] t183963 = true := by
  decide +kernel
def t183962 : CertTree := (.conflictDup 0 3 3 5)
theorem t183962_ok : checkTreeNode 11 72 13 [1,2,12,8,7,11,6,0,4,5] [10] [] t183962 = true := by
  decide +kernel
def t183961 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183961_ok : checkTreeNode 11 72 13 [1,2,0,8,7,11,6,0,4,5] [12,10] [] t183961 = true := by
  decide +kernel
def t183960 : CertTree := (.conflictDup 4 6 6 8)
theorem t183960_ok : checkTreeNode 11 72 13 [1,2,0,7,10,8,6,12,4,5] [11] [] t183960 = true := by
  decide +kernel
def t183959 : CertTree := (.conflictDup 1 3 5 7)
theorem t183959_ok : checkTreeNode 11 72 13 [1,2,12,7,10,8,6,0,4,5] [11] [] t183959 = true := by
  decide +kernel
def t183958 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183958_ok : checkTreeNode 11 72 13 [1,2,0,7,10,8,6,0,4,5] [12,11] [] t183958 = true := by
  decide +kernel
def t183957 : CertTree := (.conflictDup 5 7 7 9)
theorem t183957_ok : checkTreeNode 11 72 13 [1,2,0,7,8,10,6,12,4,5] [11] [] t183957 = true := by
  decide +kernel
def t183956 : CertTree := (.conflictDup 0 3 3 5)
theorem t183956_ok : checkTreeNode 11 72 13 [1,2,12,7,8,10,6,0,4,5] [11] [] t183956 = true := by
  decide +kernel
def t183955 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183955_ok : checkTreeNode 11 72 13 [1,2,0,7,8,10,6,0,4,5] [12,11] [] t183955 = true := by
  decide +kernel
def t183954 : CertTree := (.branch false t207875 [(2,t207876)])
theorem t183954_ok : checkTreeNode 11 72 13 [1,2,0,10,12,6,8,7,4,5] [] [] t183954 = true := by
  dsimp only [t183954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207875_ok,t207876_ok]
  decide +kernel
def t183953 : CertTree := (.conflictDup 1 4 6 10)
theorem t183953_ok : checkTreeNode 11 72 13 [1,2,12,10,0,6,8,7,4,5] [] [] t183953 = true := by
  decide +kernel
def t183952 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183952_ok : checkTreeNode 11 72 13 [1,2,0,10,0,6,8,7,4,5] [12] [] t183952 = true := by
  decide +kernel
def t183951 : CertTree := (.conflictDup 3 5 5 7)
theorem t183951_ok : checkTreeNode 11 72 13 [1,2,0,10,8,6,12,7,4,5] [] [] t183951 = true := by
  decide +kernel
def t183950 : CertTree := (.conflictDup 1 3 4 6)
theorem t183950_ok : checkTreeNode 11 72 13 [1,2,12,10,8,6,0,7,4,5] [] [] t183950 = true := by
  decide +kernel
def t183949 : CertTree := (.dual 3 [(1,p 0x1e39cc1c318818c2)] [])
theorem t183949_ok : checkTreeNode 11 72 13 [1,2,0,10,8,6,0,7,4,5] [12] [] t183949 = true := by
  decide +kernel
def t183948 : CertTree := (.conflictDup 4 7 7 10)
theorem t183948_ok : checkTreeNode 11 72 13 [1,2,0,10,8,6,7,12,4,5] [11] [] t183948 = true := by
  decide +kernel
def t183947 : CertTree := (.conflictDup 1 3 4 6)
theorem t183947_ok : checkTreeNode 11 72 13 [1,2,12,10,8,6,7,0,4,5] [11] [] t183947 = true := by
  decide +kernel
def t183946 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183946_ok : checkTreeNode 11 72 13 [1,2,0,10,8,6,7,0,4,5] [12,11] [] t183946 = true := by
  decide +kernel
def t183945 : CertTree := (.conflictDup 4 6 7 9)
theorem t183945_ok : checkTreeNode 11 72 13 [1,2,0,8,10,6,7,12,4,5] [11] [] t183945 = true := by
  decide +kernel
def t183944 : CertTree := (.conflictDup 0 4 4 7)
theorem t183944_ok : checkTreeNode 11 72 13 [1,2,12,8,10,6,7,0,4,5] [11] [] t183944 = true := by
  decide +kernel
def t183943 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183943_ok : checkTreeNode 11 72 13 [1,2,0,8,10,6,7,0,4,5] [12,11] [] t183943 = true := by
  decide +kernel
def t183942 : CertTree := (.conflictDup 4 7 7 10)
theorem t183942_ok : checkTreeNode 11 72 13 [1,2,0,10,7,6,8,12,4,5] [11] [] t183942 = true := by
  decide +kernel
def t183941 : CertTree := (.conflictDup 1 3 5 7)
theorem t183941_ok : checkTreeNode 11 72 13 [1,2,12,10,7,6,8,0,4,5] [11] [] t183941 = true := by
  decide +kernel
def t183940 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183940_ok : checkTreeNode 11 72 13 [1,2,0,10,7,6,8,0,4,5] [12,11] [] t183940 = true := by
  decide +kernel
def t183939 : CertTree := (.advance 4 6 t207874)
theorem t183939_ok : checkTreeNode 11 72 13 [1,2,0,8,7,6,12,10,4,5] [11] [] t183939 = true := by
  dsimp only [t183939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207874_ok]
  decide +kernel
def t183938 : CertTree := (.conflictDup 1 3 7 9)
theorem t183938_ok : checkTreeNode 11 72 13 [1,2,12,8,7,6,0,10,4,5] [11] [] t183938 = true := by
  decide +kernel
def t183937 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t183937_ok : checkTreeNode 11 72 13 [1,2,0,8,7,6,0,10,4,5] [12,11] [] t183937 = true := by
  decide +kernel
def t183936 : CertTree := (.conflictDup 3 6 7 10)
theorem t183936_ok : checkTreeNode 11 72 13 [1,2,0,8,7,6,10,12,4,5] [11] [] t183936 = true := by
  decide +kernel
def t183935 : CertTree := (.conflictDup 0 4 4 7)
theorem t183935_ok : checkTreeNode 11 72 13 [1,2,12,8,7,6,10,0,4,5] [11] [] t183935 = true := by
  decide +kernel
def t183934 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183934_ok : checkTreeNode 11 72 13 [1,2,0,8,7,6,10,0,4,5] [12,11] [] t183934 = true := by
  decide +kernel
def t183933 : CertTree := (.conflictDup 4 6 7 9)
theorem t183933_ok : checkTreeNode 11 72 13 [1,2,0,7,10,6,8,12,4,5] [11] [] t183933 = true := by
  decide +kernel
def t183932 : CertTree := (.conflictDup 1 3 5 7)
theorem t183932_ok : checkTreeNode 11 72 13 [1,2,12,7,10,6,8,0,4,5] [11] [] t183932 = true := by
  decide +kernel
def t183931 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183931_ok : checkTreeNode 11 72 13 [1,2,0,7,10,6,8,0,4,5] [12,11] [] t183931 = true := by
  decide +kernel
def t183930 : CertTree := (.conflictDup 3 6 7 10)
theorem t183930_ok : checkTreeNode 11 72 13 [1,2,0,7,8,6,10,12,4,5] [11] [] t183930 = true := by
  decide +kernel
def t183929 : CertTree := (.conflictDup 1 3 4 6)
theorem t183929_ok : checkTreeNode 11 72 13 [1,2,12,7,8,6,10,0,4,5] [11] [] t183929 = true := by
  decide +kernel
def t183928 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183928_ok : checkTreeNode 11 72 13 [1,2,0,7,8,6,10,0,4,5] [12,11] [] t183928 = true := by
  decide +kernel
def t183927 : CertTree := (.conflictDup 3 6 7 10)
theorem t183927_ok : checkTreeNode 11 72 13 [1,2,0,7,8,6,11,12,4,5] [10] [] t183927 = true := by
  decide +kernel
def t183926 : CertTree := (.conflictDup 1 3 4 6)
theorem t183926_ok : checkTreeNode 11 72 13 [1,2,12,7,8,6,11,0,4,5] [10] [] t183926 = true := by
  decide +kernel
def t183925 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183925_ok : checkTreeNode 11 72 13 [1,2,0,7,8,6,11,0,4,5] [12,10] [] t183925 = true := by
  decide +kernel
def t151885 : CertTree := (.branch false t183986 [(2,t183987),(4,t183988)])
theorem t151885_ok : checkTreeNode 11 72 12 [1,2,0,10,0,8,6,7,4,5] [] [] t151885 = true := by
  dsimp only [t151885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183986_ok,t183987_ok,t183988_ok]
  decide +kernel
def t151884 : CertTree := (.branch false t183983 [(2,t183984),(5,t183985)])
theorem t151884_ok : checkTreeNode 11 72 12 [1,2,0,10,8,0,6,7,4,5] [] [] t151884 = true := by
  dsimp only [t151884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183983_ok,t183984_ok,t183985_ok]
  decide +kernel
def t151883 : CertTree := (.branch false t183980 [(2,t183981),(5,t183982)])
theorem t151883_ok : checkTreeNode 11 72 12 [1,2,0,8,10,0,6,7,4,5] [] [] t151883 = true := by
  dsimp only [t151883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183980_ok,t183981_ok,t183982_ok]
  decide +kernel
def t151882 : CertTree := (.conflictDup 4 6 6 9)
theorem t151882_ok : checkTreeNode 11 72 12 [1,2,0,10,11,7,6,8,4,5] [] [] t151882 = true := by
  decide +kernel
def t151881 : CertTree := (.conflictDup 1 4 6 10)
theorem t151881_ok : checkTreeNode 11 72 12 [1,2,11,10,0,7,6,8,4,5] [] [] t151881 = true := by
  decide +kernel
def t151880 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151880_ok : checkTreeNode 11 72 12 [1,2,0,10,0,7,6,8,4,5] [11] [] t151880 = true := by
  decide +kernel
def t151879 : CertTree := (.conflictDup 3 5 7 10)
theorem t151879_ok : checkTreeNode 11 72 12 [1,2,0,11,8,7,6,10,4,5] [] [] t151879 = true := by
  decide +kernel
def t151878 : CertTree := (.conflictDup 0 3 7 9)
theorem t151878_ok : checkTreeNode 11 72 12 [1,2,11,0,8,7,6,10,4,5] [] [] t151878 = true := by
  decide +kernel
def t151877 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t151877_ok : checkTreeNode 11 72 12 [1,2,0,0,8,7,6,10,4,5] [11] [] t151877 = true := by
  decide +kernel
def t151876 : CertTree := (.conflictDup 4 6 7 9)
theorem t151876_ok : checkTreeNode 11 72 12 [1,2,0,10,8,7,6,11,4,5] [] [] t151876 = true := by
  decide +kernel
def t151875 : CertTree := (.conflictDup 1 3 5 7)
theorem t151875_ok : checkTreeNode 11 72 12 [1,2,11,10,8,7,6,0,4,5] [] [] t151875 = true := by
  decide +kernel
def t151874 : CertTree := (.branch false t183977 [(2,t183978),(7,t183979)])
theorem t151874_ok : checkTreeNode 11 72 12 [1,2,0,10,8,7,6,0,4,5] [11] [] t151874 = true := by
  dsimp only [t151874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183977_ok,t183978_ok,t183979_ok]
  decide +kernel
def t151873 : CertTree := (.conflictDup 3 5 7 10)
theorem t151873_ok : checkTreeNode 11 72 12 [1,2,0,8,11,7,6,10,4,5] [] [] t151873 = true := by
  decide +kernel
def t151872 : CertTree := (.conflictDup 2 4 7 10)
theorem t151872_ok : checkTreeNode 11 72 12 [1,2,11,8,0,7,6,10,4,5] [] [] t151872 = true := by
  decide +kernel
def t151871 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151871_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,6,10,4,5] [11] [] t151871 = true := by
  decide +kernel
def t151870 : CertTree := (.conflictDup 4 6 6 8)
theorem t151870_ok : checkTreeNode 11 72 12 [1,2,0,8,10,7,6,11,4,5] [] [] t151870 = true := by
  decide +kernel
def t151869 : CertTree := (.conflictDup 1 3 5 7)
theorem t151869_ok : checkTreeNode 11 72 12 [1,2,11,8,10,7,6,0,4,5] [] [] t151869 = true := by
  decide +kernel
def t151868 : CertTree := (.branch false t183974 [(2,t183975),(7,t183976)])
theorem t151868_ok : checkTreeNode 11 72 12 [1,2,0,8,10,7,6,0,4,5] [11] [] t151868 = true := by
  dsimp only [t151868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183974_ok,t183975_ok,t183976_ok]
  decide +kernel
def t151867 : CertTree := (.conflictDup 4 6 7 9)
theorem t151867_ok : checkTreeNode 11 72 12 [1,2,0,10,7,8,6,11,4,5] [] [] t151867 = true := by
  decide +kernel
def t151866 : CertTree := (.conflictDup 0 3 5 7)
theorem t151866_ok : checkTreeNode 11 72 12 [1,2,11,10,7,8,6,0,4,5] [] [] t151866 = true := by
  decide +kernel
def t151865 : CertTree := (.branch false t183971 [(2,t183972),(7,t183973)])
theorem t151865_ok : checkTreeNode 11 72 12 [1,2,0,10,7,8,6,0,4,5] [11] [] t151865 = true := by
  dsimp only [t151865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183971_ok,t183972_ok,t183973_ok]
  decide +kernel
def t151864 : CertTree := (.conflictDup 4 6 7 9)
theorem t151864_ok : checkTreeNode 11 72 12 [1,2,10,0,7,8,6,11,4,5] [] [] t151864 = true := by
  decide +kernel
def t151863 : CertTree := (.conflictDup 2 4 4 7)
theorem t151863_ok : checkTreeNode 11 72 12 [1,2,10,11,7,8,6,0,4,5] [] [] t151863 = true := by
  decide +kernel
def t151862 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t151862_ok : checkTreeNode 11 72 12 [1,2,10,0,7,8,6,0,4,5] [11] [] t151862 = true := by
  decide +kernel
def t151861 : CertTree := (.branch false t183969 [(2,t183970)])
theorem t151861_ok : checkTreeNode 11 72 12 [1,2,0,8,7,11,6,10,4,5] [] [] t151861 = true := by
  dsimp only [t151861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183969_ok,t183970_ok]
  decide +kernel
def t151860 : CertTree := (.conflictDup 2 4 7 10)
theorem t151860_ok : checkTreeNode 11 72 12 [1,2,11,8,7,0,6,10,4,5] [] [] t151860 = true := by
  decide +kernel
def t151859 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t151859_ok : checkTreeNode 11 72 12 [1,2,0,8,7,0,6,10,4,5] [11] [] t151859 = true := by
  decide +kernel
def t151858 : CertTree := (.conflictDup 3 5 7 9)
theorem t151858_ok : checkTreeNode 11 72 12 [1,2,0,8,7,10,6,11,4,5] [] [] t151858 = true := by
  decide +kernel
def t151857 : CertTree := (.branch false t183967 [(7,t183968)])
theorem t151857_ok : checkTreeNode 11 72 12 [1,2,11,8,7,10,6,0,4,5] [] [] t151857 = true := by
  dsimp only [t151857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183967_ok,t183968_ok]
  decide +kernel
def t151856 : CertTree := (.branch false t183964 [(2,t183965),(7,t183966)])
theorem t151856_ok : checkTreeNode 11 72 12 [1,2,0,8,7,10,6,0,4,5] [11] [] t151856 = true := by
  dsimp only [t151856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183964_ok,t183965_ok,t183966_ok]
  decide +kernel
def t151855 : CertTree := (.conflictDup 1 4 7 10)
theorem t151855_ok : checkTreeNode 11 72 12 [1,2,10,8,7,0,6,11,4,5] [] [] t151855 = true := by
  decide +kernel
def t151854 : CertTree := (.conflictDup 2 4 4 6)
theorem t151854_ok : checkTreeNode 11 72 12 [1,2,10,8,7,11,6,0,4,5] [] [] t151854 = true := by
  decide +kernel
def t151853 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t151853_ok : checkTreeNode 11 72 12 [1,2,10,8,7,0,6,0,4,5] [11] [] t151853 = true := by
  decide +kernel
def t151852 : CertTree := (.conflictDup 3 5 7 9)
theorem t151852_ok : checkTreeNode 11 72 12 [1,2,0,8,7,0,6,11,4,5] [10] [] t151852 = true := by
  decide +kernel
def t151851 : CertTree := (.branch false t183961 [(2,t183962),(7,t183963)])
theorem t151851_ok : checkTreeNode 11 72 12 [1,2,0,8,7,11,6,0,4,5] [10] [] t151851 = true := by
  dsimp only [t151851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183961_ok,t183962_ok,t183963_ok]
  decide +kernel
def t151850 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t151850_ok : checkTreeNode 11 72 12 [1,2,11,8,7,0,6,0,4,5] [10] [] t151850 = true := by
  decide +kernel
def t151849 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t151849_ok : checkTreeNode 11 72 12 [1,2,0,8,7,0,6,0,4,5] [11,10] [] t151849 = true := by
  decide +kernel
def t151848 : CertTree := (.conflictDup 3 5 6 9)
theorem t151848_ok : checkTreeNode 11 72 12 [1,2,0,7,11,10,6,8,4,5] [] [] t151848 = true := by
  decide +kernel
def t151847 : CertTree := (.conflictDup 2 4 6 9)
theorem t151847_ok : checkTreeNode 11 72 12 [1,2,11,7,0,10,6,8,4,5] [] [] t151847 = true := by
  decide +kernel
def t151846 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151846_ok : checkTreeNode 11 72 12 [1,2,0,7,0,10,6,8,4,5] [11] [] t151846 = true := by
  decide +kernel
def t151845 : CertTree := (.conflictDup 3 5 6 8)
theorem t151845_ok : checkTreeNode 11 72 12 [1,2,0,7,10,8,6,11,4,5] [] [] t151845 = true := by
  decide +kernel
def t151844 : CertTree := (.conflictDup 0 3 5 7)
theorem t151844_ok : checkTreeNode 11 72 12 [1,2,11,7,10,8,6,0,4,5] [] [] t151844 = true := by
  decide +kernel
def t151843 : CertTree := (.branch false t183958 [(2,t183959),(7,t183960)])
theorem t151843_ok : checkTreeNode 11 72 12 [1,2,0,7,10,8,6,0,4,5] [11] [] t151843 = true := by
  dsimp only [t151843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183958_ok,t183959_ok,t183960_ok]
  decide +kernel
def t151842 : CertTree := (.conflictDup 0 4 7 10)
theorem t151842_ok : checkTreeNode 11 72 12 [1,2,10,7,0,8,6,11,4,5] [] [] t151842 = true := by
  decide +kernel
def t151841 : CertTree := (.conflictDup 1 4 4 6)
theorem t151841_ok : checkTreeNode 11 72 12 [1,2,10,7,11,8,6,0,4,5] [] [] t151841 = true := by
  decide +kernel
def t151840 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t151840_ok : checkTreeNode 11 72 12 [1,2,10,7,0,8,6,0,4,5] [11] [] t151840 = true := by
  decide +kernel
def t151839 : CertTree := (.conflictDup 4 6 7 10)
theorem t151839_ok : checkTreeNode 11 72 12 [1,2,0,7,8,11,6,10,4,5] [] [] t151839 = true := by
  decide +kernel
def t151838 : CertTree := (.conflictDup 0 3 7 9)
theorem t151838_ok : checkTreeNode 11 72 12 [1,2,11,7,8,0,6,10,4,5] [] [] t151838 = true := by
  decide +kernel
def t151837 : CertTree := (.dual 7 [(1,p 0x44731431882c418820c2)] [])
theorem t151837_ok : checkTreeNode 11 72 12 [1,2,0,7,8,0,6,10,4,5] [11] [] t151837 = true := by
  decide +kernel
def t151836 : CertTree := (.conflictDup 3 5 7 9)
theorem t151836_ok : checkTreeNode 11 72 12 [1,2,0,7,8,10,6,11,4,5] [] [] t151836 = true := by
  decide +kernel
def t151835 : CertTree := (.conflictDup 2 4 4 6)
theorem t151835_ok : checkTreeNode 11 72 12 [1,2,11,7,8,10,6,0,4,5] [] [] t151835 = true := by
  decide +kernel
def t151834 : CertTree := (.branch false t183955 [(2,t183956),(7,t183957)])
theorem t151834_ok : checkTreeNode 11 72 12 [1,2,0,7,8,10,6,0,4,5] [11] [] t151834 = true := by
  dsimp only [t151834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183955_ok,t183956_ok,t183957_ok]
  decide +kernel
def t151833 : CertTree := (.conflictDup 0 4 7 10)
theorem t151833_ok : checkTreeNode 11 72 12 [1,2,10,7,8,0,6,11,4,5] [] [] t151833 = true := by
  decide +kernel
def t151832 : CertTree := (.conflictDup 2 4 5 7)
theorem t151832_ok : checkTreeNode 11 72 12 [1,2,10,7,8,11,6,0,4,5] [] [] t151832 = true := by
  decide +kernel
def t151831 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t151831_ok : checkTreeNode 11 72 12 [1,2,10,7,8,0,6,0,4,5] [11] [] t151831 = true := by
  decide +kernel
def t151830 : CertTree := (.branch false t183952 [(2,t183953),(4,t183954)])
theorem t151830_ok : checkTreeNode 11 72 12 [1,2,0,10,0,6,8,7,4,5] [] [] t151830 = true := by
  dsimp only [t151830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183952_ok,t183953_ok,t183954_ok]
  decide +kernel
def t151829 : CertTree := (.branch false t183949 [(2,t183950),(6,t183951)])
theorem t151829_ok : checkTreeNode 11 72 12 [1,2,0,10,8,6,0,7,4,5] [] [] t151829 = true := by
  dsimp only [t151829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183949_ok,t183950_ok,t183951_ok]
  decide +kernel
def t151828 : CertTree := (.conflictDup 3 5 5 8)
theorem t151828_ok : checkTreeNode 11 72 12 [1,2,0,11,10,6,7,8,4,5] [] [] t151828 = true := by
  decide +kernel
def t151827 : CertTree := (.conflictDup 1 3 5 7)
theorem t151827_ok : checkTreeNode 11 72 12 [1,2,11,0,10,6,7,8,4,5] [] [] t151827 = true := by
  decide +kernel
def t151826 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t151826_ok : checkTreeNode 11 72 12 [1,2,0,0,10,6,7,8,4,5] [11] [] t151826 = true := by
  decide +kernel
def t151825 : CertTree := (.conflictDup 4 6 7 10)
theorem t151825_ok : checkTreeNode 11 72 12 [1,2,0,10,11,6,7,8,4,5] [] [] t151825 = true := by
  decide +kernel
def t151824 : CertTree := (.conflictDup 0 4 6 10)
theorem t151824_ok : checkTreeNode 11 72 12 [1,2,11,10,0,6,7,8,4,5] [] [] t151824 = true := by
  decide +kernel
def t151823 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151823_ok : checkTreeNode 11 72 12 [1,2,0,10,0,6,7,8,4,5] [11] [] t151823 = true := by
  decide +kernel
def t151822 : CertTree := (.conflictDup 3 5 6 8)
theorem t151822_ok : checkTreeNode 11 72 12 [1,2,0,10,8,6,7,11,4,5] [] [] t151822 = true := by
  decide +kernel
def t151821 : CertTree := (.conflictDup 1 3 5 7)
theorem t151821_ok : checkTreeNode 11 72 12 [1,2,11,10,8,6,7,0,4,5] [] [] t151821 = true := by
  decide +kernel
def t151820 : CertTree := (.branch false t183946 [(2,t183947),(7,t183948)])
theorem t151820_ok : checkTreeNode 11 72 12 [1,2,0,10,8,6,7,0,4,5] [11] [] t151820 = true := by
  dsimp only [t151820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183946_ok,t183947_ok,t183948_ok]
  decide +kernel
def t151819 : CertTree := (.conflictDup 3 5 7 10)
theorem t151819_ok : checkTreeNode 11 72 12 [1,2,0,8,11,6,7,10,4,5] [] [] t151819 = true := by
  decide +kernel
def t151818 : CertTree := (.conflictDup 2 4 7 10)
theorem t151818_ok : checkTreeNode 11 72 12 [1,2,11,8,0,6,7,10,4,5] [] [] t151818 = true := by
  decide +kernel
def t151817 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t151817_ok : checkTreeNode 11 72 12 [1,2,0,8,0,6,7,10,4,5] [11] [] t151817 = true := by
  decide +kernel
def t151816 : CertTree := (.conflictDup 3 5 6 8)
theorem t151816_ok : checkTreeNode 11 72 12 [1,2,0,8,10,6,7,11,4,5] [] [] t151816 = true := by
  decide +kernel
def t151815 : CertTree := (.conflictDup 1 3 5 7)
theorem t151815_ok : checkTreeNode 11 72 12 [1,2,11,8,10,6,7,0,4,5] [] [] t151815 = true := by
  decide +kernel
def t151814 : CertTree := (.branch false t183943 [(2,t183944),(7,t183945)])
theorem t151814_ok : checkTreeNode 11 72 12 [1,2,0,8,10,6,7,0,4,5] [11] [] t151814 = true := by
  dsimp only [t151814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183943_ok,t183944_ok,t183945_ok]
  decide +kernel
def t151813 : CertTree := (.conflictDup 3 5 6 8)
theorem t151813_ok : checkTreeNode 11 72 12 [1,2,0,11,7,6,10,8,4,5] [] [] t151813 = true := by
  decide +kernel
def t151812 : CertTree := (.conflictDup 1 3 4 6)
theorem t151812_ok : checkTreeNode 11 72 12 [1,2,11,0,7,6,10,8,4,5] [] [] t151812 = true := by
  decide +kernel
def t151811 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t151811_ok : checkTreeNode 11 72 12 [1,2,0,0,7,6,10,8,4,5] [11] [] t151811 = true := by
  decide +kernel
def t151810 : CertTree := (.conflictDup 3 6 6 9)
theorem t151810_ok : checkTreeNode 11 72 12 [1,2,0,10,7,6,8,11,4,5] [] [] t151810 = true := by
  decide +kernel
def t151809 : CertTree := (.conflictDup 0 3 5 7)
theorem t151809_ok : checkTreeNode 11 72 12 [1,2,11,10,7,6,8,0,4,5] [] [] t151809 = true := by
  decide +kernel
def t151808 : CertTree := (.branch false t183940 [(2,t183941),(7,t183942)])
theorem t151808_ok : checkTreeNode 11 72 12 [1,2,0,10,7,6,8,0,4,5] [11] [] t151808 = true := by
  dsimp only [t151808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183940_ok,t183941_ok,t183942_ok]
  decide +kernel
def t151807 : CertTree := (.conflictDup 3 6 6 8)
theorem t151807_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,11,10,4,5] [] [] t151807 = true := by
  decide +kernel
def t151806 : CertTree := (.conflictDup 2 4 7 10)
theorem t151806_ok : checkTreeNode 11 72 12 [1,2,11,8,7,6,0,10,4,5] [] [] t151806 = true := by
  decide +kernel
def t151805 : CertTree := (.branch false t183937 [(2,t183938),(6,t183939)])
theorem t151805_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,0,10,4,5] [11] [] t151805 = true := by
  dsimp only [t151805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183937_ok,t183938_ok,t183939_ok]
  decide +kernel
def t151804 : CertTree := (.conflictDup 3 5 7 9)
theorem t151804_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,10,11,4,5] [] [] t151804 = true := by
  decide +kernel
def t151803 : CertTree := (.conflictDup 1 3 4 6)
theorem t151803_ok : checkTreeNode 11 72 12 [1,2,11,8,7,6,10,0,4,5] [] [] t151803 = true := by
  decide +kernel
def t151802 : CertTree := (.branch false t183934 [(2,t183935),(7,t183936)])
theorem t151802_ok : checkTreeNode 11 72 12 [1,2,0,8,7,6,10,0,4,5] [11] [] t151802 = true := by
  dsimp only [t151802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183934_ok,t183935_ok,t183936_ok]
  decide +kernel
def t151801 : CertTree := (.conflictDup 4 6 7 10)
theorem t151801_ok : checkTreeNode 11 72 12 [1,2,0,7,11,6,10,8,4,5] [] [] t151801 = true := by
  decide +kernel
def t151800 : CertTree := (.conflictDup 2 4 6 8)
theorem t151800_ok : checkTreeNode 11 72 12 [1,2,11,7,0,6,10,8,4,5] [] [] t151800 = true := by
  decide +kernel
def t151799 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t151799_ok : checkTreeNode 11 72 12 [1,2,0,7,0,6,10,8,4,5] [11] [] t151799 = true := by
  decide +kernel
def t151798 : CertTree := (.conflictDup 3 6 6 9)
theorem t151798_ok : checkTreeNode 11 72 12 [1,2,0,7,10,6,8,11,4,5] [] [] t151798 = true := by
  decide +kernel
def t151797 : CertTree := (.conflictDup 0 3 5 7)
theorem t151797_ok : checkTreeNode 11 72 12 [1,2,11,7,10,6,8,0,4,5] [] [] t151797 = true := by
  decide +kernel
def t151796 : CertTree := (.branch false t183931 [(2,t183932),(7,t183933)])
theorem t151796_ok : checkTreeNode 11 72 12 [1,2,0,7,10,6,8,0,4,5] [11] [] t151796 = true := by
  dsimp only [t151796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183931_ok,t183932_ok,t183933_ok]
  decide +kernel
def t151795 : CertTree := (.conflictDup 0 4 7 10)
theorem t151795_ok : checkTreeNode 11 72 12 [1,2,10,7,0,6,8,11,4,5] [] [] t151795 = true := by
  decide +kernel
def t151794 : CertTree := (.conflictDup 2 4 4 6)
theorem t151794_ok : checkTreeNode 11 72 12 [1,2,10,7,11,6,8,0,4,5] [] [] t151794 = true := by
  decide +kernel
def t151793 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t151793_ok : checkTreeNode 11 72 12 [1,2,10,7,0,6,8,0,4,5] [11] [] t151793 = true := by
  decide +kernel
def t151792 : CertTree := (.conflictDup 3 5 7 9)
theorem t151792_ok : checkTreeNode 11 72 12 [1,2,0,7,8,6,10,11,4,5] [] [] t151792 = true := by
  decide +kernel
def t151791 : CertTree := (.conflictDup 0 3 4 6)
theorem t151791_ok : checkTreeNode 11 72 12 [1,2,11,7,8,6,10,0,4,5] [] [] t151791 = true := by
  decide +kernel
def t151790 : CertTree := (.branch false t183928 [(2,t183929),(7,t183930)])
theorem t151790_ok : checkTreeNode 11 72 12 [1,2,0,7,8,6,10,0,4,5] [11] [] t151790 = true := by
  dsimp only [t151790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183928_ok,t183929_ok,t183930_ok]
  decide +kernel
def t151789 : CertTree := (.conflictDup 3 5 7 9)
theorem t151789_ok : checkTreeNode 11 72 12 [1,2,0,7,8,6,0,11,4,5] [10] [] t151789 = true := by
  decide +kernel
def t151788 : CertTree := (.branch false t183925 [(2,t183926),(7,t183927)])
theorem t151788_ok : checkTreeNode 11 72 12 [1,2,0,7,8,6,11,0,4,5] [10] [] t151788 = true := by
  dsimp only [t151788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183925_ok,t183926_ok,t183927_ok]
  decide +kernel
def t151787 : CertTree := (.conflictDup 0 3 4 6)
theorem t151787_ok : checkTreeNode 11 72 12 [1,2,11,7,8,6,0,0,4,5] [10] [] t151787 = true := by
  decide +kernel
def t151786 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151786_ok : checkTreeNode 11 72 12 [1,2,0,7,8,6,0,0,4,5] [11,10] [] t151786 = true := by
  decide +kernel
def t113620 : CertTree := (.dual 9999 [(3333,p 0xb1c318818c2)] [])
theorem t113620_ok : checkTreeNode 11 72 11 [1,2,0,0,10,8,6,7,4,5] [] [] t113620 = true := by
  decide +kernel
def t113619 : CertTree := (.advance 7 9 t151885)
theorem t113619_ok : checkTreeNode 11 72 11 [1,2,0,10,0,8,6,7,4,5] [] [] t113619 = true := by
  dsimp only [t113619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151885_ok]
  decide +kernel
def t113618 : CertTree := (.conflictDup 0 3 6 8)
theorem t113618_ok : checkTreeNode 11 72 11 [1,2,10,0,0,8,6,7,4,5] [] [] t113618 = true := by
  decide +kernel
def t113617 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t113617_ok : checkTreeNode 11 72 11 [1,2,0,0,0,8,6,7,4,5] [10] [] t113617 = true := by
  decide +kernel
def t113616 : CertTree := (.conflictDup 5 7 7 10)
theorem t113616_ok : checkTreeNode 11 72 11 [1,2,0,0,8,10,6,7,4,5] [] [] t113616 = true := by
  decide +kernel
def t113615 : CertTree := (.advance 7 9 t151884)
theorem t113615_ok : checkTreeNode 11 72 11 [1,2,0,10,8,0,6,7,4,5] [] [] t113615 = true := by
  dsimp only [t113615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151884_ok]
  decide +kernel
def t113614 : CertTree := (.conflictDup 0 3 6 8)
theorem t113614_ok : checkTreeNode 11 72 11 [1,2,10,0,8,0,6,7,4,5] [] [] t113614 = true := by
  decide +kernel
def t113613 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t113613_ok : checkTreeNode 11 72 11 [1,2,0,0,8,0,6,7,4,5] [10] [] t113613 = true := by
  decide +kernel
def t113612 : CertTree := (.conflictDup 5 7 7 10)
theorem t113612_ok : checkTreeNode 11 72 11 [1,2,0,8,0,10,6,7,4,5] [] [] t113612 = true := by
  decide +kernel
def t113611 : CertTree := (.advance 7 9 t151883)
theorem t113611_ok : checkTreeNode 11 72 11 [1,2,0,8,10,0,6,7,4,5] [] [] t113611 = true := by
  dsimp only [t113611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151883_ok]
  decide +kernel
def t113610 : CertTree := (.conflictDup 0 3 6 8)
theorem t113610_ok : checkTreeNode 11 72 11 [1,2,10,8,0,0,6,7,4,5] [] [] t113610 = true := by
  decide +kernel
def t113609 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113609_ok : checkTreeNode 11 72 11 [1,2,0,8,0,0,6,7,4,5] [10] [] t113609 = true := by
  decide +kernel
def t113608 : CertTree := (.conflictDup 4 6 7 10)
theorem t113608_ok : checkTreeNode 11 72 11 [1,2,0,0,10,7,6,8,4,5] [] [] t113608 = true := by
  decide +kernel
def t113607 : CertTree := (.branch false t151880 [(2,t151881),(4,t151882)])
theorem t113607_ok : checkTreeNode 11 72 11 [1,2,0,10,0,7,6,8,4,5] [] [] t113607 = true := by
  dsimp only [t113607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151880_ok,t151881_ok,t151882_ok]
  decide +kernel
def t113606 : CertTree := (.conflictDup 1 3 7 9)
theorem t113606_ok : checkTreeNode 11 72 11 [1,2,10,0,0,7,6,8,4,5] [] [] t113606 = true := by
  decide +kernel
def t113605 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t113605_ok : checkTreeNode 11 72 11 [1,2,0,0,0,7,6,8,4,5] [10] [] t113605 = true := by
  decide +kernel
def t113604 : CertTree := (.branch false t151877 [(2,t151878),(3,t151879)])
theorem t113604_ok : checkTreeNode 11 72 11 [1,2,0,0,8,7,6,10,4,5] [] [] t113604 = true := by
  dsimp only [t113604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151877_ok,t151878_ok,t151879_ok]
  decide +kernel
def t113603 : CertTree := (.branch false t151874 [(2,t151875),(7,t151876)])
theorem t113603_ok : checkTreeNode 11 72 11 [1,2,0,10,8,7,6,0,4,5] [] [] t113603 = true := by
  dsimp only [t113603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151874_ok,t151875_ok,t151876_ok]
  decide +kernel
def t113602 : CertTree := (.conflictDup 0 3 5 7)
theorem t113602_ok : checkTreeNode 11 72 11 [1,2,10,0,8,7,6,0,4,5] [] [] t113602 = true := by
  decide +kernel
def t113601 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x12840b1c318818c2)] [])
theorem t113601_ok : checkTreeNode 11 72 11 [1,2,0,0,8,7,6,0,4,5] [10] [] t113601 = true := by
  decide +kernel
def t113600 : CertTree := (.branch false t151871 [(2,t151872),(4,t151873)])
theorem t113600_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,6,10,4,5] [] [] t113600 = true := by
  dsimp only [t113600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151871_ok,t151872_ok,t151873_ok]
  decide +kernel
def t113599 : CertTree := (.branch false t151868 [(2,t151869),(7,t151870)])
theorem t113599_ok : checkTreeNode 11 72 11 [1,2,0,8,10,7,6,0,4,5] [] [] t113599 = true := by
  dsimp only [t113599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151868_ok,t151869_ok,t151870_ok]
  decide +kernel
def t113598 : CertTree := (.conflictDup 0 3 5 7)
theorem t113598_ok : checkTreeNode 11 72 11 [1,2,10,8,0,7,6,0,4,5] [] [] t113598 = true := by
  decide +kernel
def t113597 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t113597_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,6,0,4,5] [10] [] t113597 = true := by
  decide +kernel
def t113596 : CertTree := (.conflictDup 4 6 7 10)
theorem t113596_ok : checkTreeNode 11 72 11 [1,2,0,0,7,10,6,8,4,5] [] [] t113596 = true := by
  decide +kernel
def t113595 : CertTree := (.conflictDup 3 5 7 10)
theorem t113595_ok : checkTreeNode 11 72 11 [1,2,0,10,7,0,6,8,4,5] [] [] t113595 = true := by
  decide +kernel
def t113594 : CertTree := (.conflictDup 1 3 7 9)
theorem t113594_ok : checkTreeNode 11 72 11 [1,2,10,0,7,0,6,8,4,5] [] [] t113594 = true := by
  decide +kernel
def t113593 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t113593_ok : checkTreeNode 11 72 11 [1,2,0,0,7,0,6,8,4,5] [10] [] t113593 = true := by
  decide +kernel
def t113592 : CertTree := (.conflictDup 5 7 7 9)
theorem t113592_ok : checkTreeNode 11 72 11 [1,2,0,0,7,8,6,10,4,5] [] [] t113592 = true := by
  decide +kernel
def t113591 : CertTree := (.branch false t151865 [(2,t151866),(7,t151867)])
theorem t113591_ok : checkTreeNode 11 72 11 [1,2,0,10,7,8,6,0,4,5] [] [] t113591 = true := by
  dsimp only [t113591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151865_ok,t151866_ok,t151867_ok]
  decide +kernel
def t113590 : CertTree := (.branch false t151862 [(3,t151863),(7,t151864)])
theorem t113590_ok : checkTreeNode 11 72 11 [1,2,10,0,7,8,6,0,4,5] [] [] t113590 = true := by
  dsimp only [t113590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151862_ok,t151863_ok,t151864_ok]
  decide +kernel
def t113589 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x12840b1c318818c2)] [])
theorem t113589_ok : checkTreeNode 11 72 11 [1,2,0,0,7,8,6,0,4,5] [10] [] t113589 = true := by
  decide +kernel
def t113588 : CertTree := (.branch false t151859 [(2,t151860),(5,t151861)])
theorem t113588_ok : checkTreeNode 11 72 11 [1,2,0,8,7,0,6,10,4,5] [] [] t113588 = true := by
  dsimp only [t113588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151859_ok,t151860_ok,t151861_ok]
  decide +kernel
def t113587 : CertTree := (.branch false t151856 [(2,t151857),(7,t151858)])
theorem t113587_ok : checkTreeNode 11 72 11 [1,2,0,8,7,10,6,0,4,5] [] [] t113587 = true := by
  dsimp only [t113587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151856_ok,t151857_ok,t151858_ok]
  decide +kernel
def t113586 : CertTree := (.branch false t151853 [(5,t151854),(7,t151855)])
theorem t113586_ok : checkTreeNode 11 72 11 [1,2,10,8,7,0,6,0,4,5] [] [] t113586 = true := by
  dsimp only [t113586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151853_ok,t151854_ok,t151855_ok]
  decide +kernel
def t113585 : CertTree := (.branch false t151849 [(2,t151850),(5,t151851),(7,t151852)])
theorem t113585_ok : checkTreeNode 11 72 11 [1,2,0,8,7,0,6,0,4,5] [10] [] t113585 = true := by
  dsimp only [t113585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151849_ok,t151850_ok,t151851_ok,t151852_ok]
  decide +kernel
def t113584 : CertTree := (.branch false t151846 [(2,t151847),(4,t151848)])
theorem t113584_ok : checkTreeNode 11 72 11 [1,2,0,7,0,10,6,8,4,5] [] [] t113584 = true := by
  dsimp only [t113584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151846_ok,t151847_ok,t151848_ok]
  decide +kernel
def t113583 : CertTree := (.conflictDup 3 5 7 10)
theorem t113583_ok : checkTreeNode 11 72 11 [1,2,0,7,10,0,6,8,4,5] [] [] t113583 = true := by
  decide +kernel
def t113582 : CertTree := (.conflictDup 2 4 7 10)
theorem t113582_ok : checkTreeNode 11 72 11 [1,2,10,7,0,0,6,8,4,5] [] [] t113582 = true := by
  decide +kernel
def t113581 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113581_ok : checkTreeNode 11 72 11 [1,2,0,7,0,0,6,8,4,5] [10] [] t113581 = true := by
  decide +kernel
def t113580 : CertTree := (.conflictDup 5 7 7 9)
theorem t113580_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,6,10,4,5] [] [] t113580 = true := by
  decide +kernel
def t113579 : CertTree := (.branch false t151843 [(2,t151844),(7,t151845)])
theorem t113579_ok : checkTreeNode 11 72 11 [1,2,0,7,10,8,6,0,4,5] [] [] t113579 = true := by
  dsimp only [t113579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151843_ok,t151844_ok,t151845_ok]
  decide +kernel
def t113578 : CertTree := (.branch false t151840 [(4,t151841),(7,t151842)])
theorem t113578_ok : checkTreeNode 11 72 11 [1,2,10,7,0,8,6,0,4,5] [] [] t113578 = true := by
  dsimp only [t113578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151840_ok,t151841_ok,t151842_ok]
  decide +kernel
def t113577 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t113577_ok : checkTreeNode 11 72 11 [1,2,0,7,0,8,6,0,4,5] [10] [] t113577 = true := by
  decide +kernel
def t113576 : CertTree := (.branch false t151837 [(2,t151838),(5,t151839)])
theorem t113576_ok : checkTreeNode 11 72 11 [1,2,0,7,8,0,6,10,4,5] [] [] t113576 = true := by
  dsimp only [t113576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151837_ok,t151838_ok,t151839_ok]
  decide +kernel
def t113575 : CertTree := (.branch false t151834 [(2,t151835),(7,t151836)])
theorem t113575_ok : checkTreeNode 11 72 11 [1,2,0,7,8,10,6,0,4,5] [] [] t113575 = true := by
  dsimp only [t113575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151834_ok,t151835_ok,t151836_ok]
  decide +kernel
def t113574 : CertTree := (.branch false t151831 [(5,t151832),(7,t151833)])
theorem t113574_ok : checkTreeNode 11 72 11 [1,2,10,7,8,0,6,0,4,5] [] [] t113574 = true := by
  dsimp only [t113574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151831_ok,t151832_ok,t151833_ok]
  decide +kernel
def t113573 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t113573_ok : checkTreeNode 11 72 11 [1,2,0,7,8,0,6,0,4,5] [10] [] t113573 = true := by
  decide +kernel
def t113572 : CertTree := (.conflictDup 4 6 7 10)
theorem t113572_ok : checkTreeNode 11 72 11 [1,2,0,0,10,6,8,7,4,5] [] [] t113572 = true := by
  decide +kernel
def t113571 : CertTree := (.advance 7 9 t151830)
theorem t113571_ok : checkTreeNode 11 72 11 [1,2,0,10,0,6,8,7,4,5] [] [] t113571 = true := by
  dsimp only [t113571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151830_ok]
  decide +kernel
def t113570 : CertTree := (.dual 5 [(1,p 0x1a48841842082102),(1,p 0x1a2108)] [])
theorem t113570_ok : checkTreeNode 11 72 11 [1,2,10,0,0,6,8,7,4,5] [] [] t113570 = true := by
  decide +kernel
def t113569 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t113569_ok : checkTreeNode 11 72 11 [1,2,0,0,0,6,8,7,4,5] [10] [] t113569 = true := by
  decide +kernel
def t113568 : CertTree := (.conflictDup 5 7 7 10)
theorem t113568_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,10,7,4,5] [] [] t113568 = true := by
  decide +kernel
def t113567 : CertTree := (.advance 7 9 t151829)
theorem t113567_ok : checkTreeNode 11 72 11 [1,2,0,10,8,6,0,7,4,5] [] [] t113567 = true := by
  dsimp only [t113567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151829_ok]
  decide +kernel
def t113566 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t113566_ok : checkTreeNode 11 72 11 [1,2,10,0,8,6,0,7,4,5] [] [] t113566 = true := by
  decide +kernel
def t113565 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t113565_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,0,7,4,5] [10] [] t113565 = true := by
  decide +kernel
def t113564 : CertTree := (.conflictDup 5 7 7 10)
theorem t113564_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,10,7,4,5] [] [] t113564 = true := by
  decide +kernel
def t113563 : CertTree := (.conflictDup 4 6 7 10)
theorem t113563_ok : checkTreeNode 11 72 11 [1,2,0,8,10,6,0,7,4,5] [] [] t113563 = true := by
  decide +kernel
def t113562 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t113562_ok : checkTreeNode 11 72 11 [1,2,10,8,0,6,0,7,4,5] [] [] t113562 = true := by
  decide +kernel
def t113561 : CertTree := (.dual 10002 [(1667,p 0x131ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t113561_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,0,7,4,5] [10] [] t113561 = true := by
  decide +kernel
def t113560 : CertTree := (.branch false t151826 [(2,t151827),(3,t151828)])
theorem t113560_ok : checkTreeNode 11 72 11 [1,2,0,0,10,6,7,8,4,5] [] [] t113560 = true := by
  dsimp only [t113560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151826_ok,t151827_ok,t151828_ok]
  decide +kernel
def t113559 : CertTree := (.branch false t151823 [(2,t151824),(4,t151825)])
theorem t113559_ok : checkTreeNode 11 72 11 [1,2,0,10,0,6,7,8,4,5] [] [] t113559 = true := by
  dsimp only [t113559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151823_ok,t151824_ok,t151825_ok]
  decide +kernel
def t113558 : CertTree := (.conflictDup 1 3 7 9)
theorem t113558_ok : checkTreeNode 11 72 11 [1,2,10,0,0,6,7,8,4,5] [] [] t113558 = true := by
  decide +kernel
def t113557 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t113557_ok : checkTreeNode 11 72 11 [1,2,0,0,0,6,7,8,4,5] [10] [] t113557 = true := by
  decide +kernel
def t113556 : CertTree := (.conflictDup 4 6 7 9)
theorem t113556_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,7,10,4,5] [] [] t113556 = true := by
  decide +kernel
def t113555 : CertTree := (.branch false t151820 [(2,t151821),(7,t151822)])
theorem t113555_ok : checkTreeNode 11 72 11 [1,2,0,10,8,6,7,0,4,5] [] [] t113555 = true := by
  dsimp only [t113555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151820_ok,t151821_ok,t151822_ok]
  decide +kernel
def t113554 : CertTree := (.conflictDup 0 3 5 7)
theorem t113554_ok : checkTreeNode 11 72 11 [1,2,10,0,8,6,7,0,4,5] [] [] t113554 = true := by
  decide +kernel
def t113553 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x12840b1c318818c2)] [])
theorem t113553_ok : checkTreeNode 11 72 11 [1,2,0,0,8,6,7,0,4,5] [10] [] t113553 = true := by
  decide +kernel
def t113552 : CertTree := (.branch false t151817 [(2,t151818),(4,t151819)])
theorem t113552_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,7,10,4,5] [] [] t113552 = true := by
  dsimp only [t113552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151817_ok,t151818_ok,t151819_ok]
  decide +kernel
def t113551 : CertTree := (.branch false t151814 [(2,t151815),(7,t151816)])
theorem t113551_ok : checkTreeNode 11 72 11 [1,2,0,8,10,6,7,0,4,5] [] [] t113551 = true := by
  dsimp only [t113551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151814_ok,t151815_ok,t151816_ok]
  decide +kernel
def t113550 : CertTree := (.conflictDup 0 3 5 7)
theorem t113550_ok : checkTreeNode 11 72 11 [1,2,10,8,0,6,7,0,4,5] [] [] t113550 = true := by
  decide +kernel
def t113549 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t113549_ok : checkTreeNode 11 72 11 [1,2,0,8,0,6,7,0,4,5] [10] [] t113549 = true := by
  decide +kernel
def t113548 : CertTree := (.branch false t151811 [(2,t151812),(3,t151813)])
theorem t113548_ok : checkTreeNode 11 72 11 [1,2,0,0,7,6,10,8,4,5] [] [] t113548 = true := by
  dsimp only [t113548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151811_ok,t151812_ok,t151813_ok]
  decide +kernel
def t113547 : CertTree := (.conflictDup 3 5 7 10)
theorem t113547_ok : checkTreeNode 11 72 11 [1,2,0,10,7,6,0,8,4,5] [] [] t113547 = true := by
  decide +kernel
def t113546 : CertTree := (.conflictDup 1 3 7 9)
theorem t113546_ok : checkTreeNode 11 72 11 [1,2,10,0,7,6,0,8,4,5] [] [] t113546 = true := by
  decide +kernel
def t113545 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t113545_ok : checkTreeNode 11 72 11 [1,2,0,0,7,6,0,8,4,5] [10] [] t113545 = true := by
  decide +kernel
def t113544 : CertTree := (.conflictDup 5 7 7 9)
theorem t113544_ok : checkTreeNode 11 72 11 [1,2,0,0,7,6,8,10,4,5] [] [] t113544 = true := by
  decide +kernel
def t113543 : CertTree := (.branch false t151808 [(2,t151809),(7,t151810)])
theorem t113543_ok : checkTreeNode 11 72 11 [1,2,0,10,7,6,8,0,4,5] [] [] t113543 = true := by
  dsimp only [t113543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151808_ok,t151809_ok,t151810_ok]
  decide +kernel
def t113542 : CertTree := (.conflictDup 0 3 4 6)
theorem t113542_ok : checkTreeNode 11 72 11 [1,2,10,0,7,6,8,0,4,5] [] [] t113542 = true := by
  decide +kernel
def t113541 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x12840b1c318818c2)] [])
theorem t113541_ok : checkTreeNode 11 72 11 [1,2,0,0,7,6,8,0,4,5] [10] [] t113541 = true := by
  decide +kernel
def t113540 : CertTree := (.branch false t151805 [(2,t151806),(6,t151807)])
theorem t113540_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,0,10,4,5] [] [] t113540 = true := by
  dsimp only [t113540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151805_ok,t151806_ok,t151807_ok]
  decide +kernel
def t113539 : CertTree := (.branch false t151802 [(2,t151803),(7,t151804)])
theorem t113539_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,10,0,4,5] [] [] t113539 = true := by
  dsimp only [t113539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151802_ok,t151803_ok,t151804_ok]
  decide +kernel
def t113538 : CertTree := (.conflictDup 0 3 4 6)
theorem t113538_ok : checkTreeNode 11 72 11 [1,2,10,8,7,6,0,0,4,5] [] [] t113538 = true := by
  decide +kernel
def t113537 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t113537_ok : checkTreeNode 11 72 11 [1,2,0,8,7,6,0,0,4,5] [10] [] t113537 = true := by
  decide +kernel
def t113536 : CertTree := (.branch false t151799 [(2,t151800),(4,t151801)])
theorem t113536_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,10,8,4,5] [] [] t113536 = true := by
  dsimp only [t113536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151799_ok,t151800_ok,t151801_ok]
  decide +kernel
def t113535 : CertTree := (.conflictDup 3 5 7 10)
theorem t113535_ok : checkTreeNode 11 72 11 [1,2,0,7,10,6,0,8,4,5] [] [] t113535 = true := by
  decide +kernel
def t113534 : CertTree := (.conflictDup 2 4 7 10)
theorem t113534_ok : checkTreeNode 11 72 11 [1,2,10,7,0,6,0,8,4,5] [] [] t113534 = true := by
  decide +kernel
def t113533 : CertTree := (.dual 10002 [(1667,p 0x131ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t113533_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,0,8,4,5] [10] [] t113533 = true := by
  decide +kernel
def t113532 : CertTree := (.conflictDup 5 7 7 9)
theorem t113532_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,8,10,4,5] [] [] t113532 = true := by
  decide +kernel
def t113531 : CertTree := (.branch false t151796 [(2,t151797),(7,t151798)])
theorem t113531_ok : checkTreeNode 11 72 11 [1,2,0,7,10,6,8,0,4,5] [] [] t113531 = true := by
  dsimp only [t113531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151796_ok,t151797_ok,t151798_ok]
  decide +kernel
def t113530 : CertTree := (.branch false t151793 [(4,t151794),(7,t151795)])
theorem t113530_ok : checkTreeNode 11 72 11 [1,2,10,7,0,6,8,0,4,5] [] [] t113530 = true := by
  dsimp only [t113530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151793_ok,t151794_ok,t151795_ok]
  decide +kernel
def t113529 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t113529_ok : checkTreeNode 11 72 11 [1,2,0,7,0,6,8,0,4,5] [10] [] t113529 = true := by
  decide +kernel
def t113528 : CertTree := (.conflictDup 4 6 7 9)
theorem t113528_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,0,10,4,5] [] [] t113528 = true := by
  decide +kernel
def t113527 : CertTree := (.branch false t151790 [(2,t151791),(7,t151792)])
theorem t113527_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,10,0,4,5] [] [] t113527 = true := by
  dsimp only [t113527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151790_ok,t151791_ok,t151792_ok]
  decide +kernel
def t113526 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t113526_ok : checkTreeNode 11 72 11 [1,2,10,7,8,6,0,0,4,5] [] [] t113526 = true := by
  decide +kernel
def t113525 : CertTree := (.branch false t151786 [(2,t151787),(6,t151788),(7,t151789)])
theorem t113525_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,0,0,4,5] [10] [] t113525 = true := by
  dsimp only [t113525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151786_ok,t151787_ok,t151788_ok,t151789_ok]
  decide +kernel
def t74597 : CertTree := (.branch false t113617 [(2,t113618),(3,t113619),(4,t113620)])
theorem t74597_ok : checkTreeNode 11 72 10 [1,2,0,0,0,8,6,7,4,5] [] [] t74597 = true := by
  dsimp only [t74597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113617_ok,t113618_ok,t113619_ok,t113620_ok]
  decide +kernel
def t74596 : CertTree := (.branch false t113613 [(2,t113614),(3,t113615),(5,t113616)])
theorem t74596_ok : checkTreeNode 11 72 10 [1,2,0,0,8,0,6,7,4,5] [] [] t74596 = true := by
  dsimp only [t74596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113613_ok,t113614_ok,t113615_ok,t113616_ok]
  decide +kernel
def t74595 : CertTree := (.branch false t113609 [(2,t113610),(4,t113611),(5,t113612)])
theorem t74595_ok : checkTreeNode 11 72 10 [1,2,0,8,0,0,6,7,4,5] [] [] t74595 = true := by
  dsimp only [t74595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113609_ok,t113610_ok,t113611_ok,t113612_ok]
  decide +kernel
def t74594 : CertTree := (.branch false t113605 [(2,t113606),(3,t113607),(4,t113608)])
theorem t74594_ok : checkTreeNode 11 72 10 [1,2,0,0,0,7,6,8,4,5] [] [] t74594 = true := by
  dsimp only [t74594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113605_ok,t113606_ok,t113607_ok,t113608_ok]
  decide +kernel
def t74593 : CertTree := (.branch false t113601 [(2,t113602),(3,t113603),(7,t113604)])
theorem t74593_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,6,0,4,5] [] [] t74593 = true := by
  dsimp only [t74593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113601_ok,t113602_ok,t113603_ok,t113604_ok]
  decide +kernel
def t74592 : CertTree := (.branch false t113597 [(2,t113598),(4,t113599),(7,t113600)])
theorem t74592_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,6,0,4,5] [] [] t74592 = true := by
  dsimp only [t74592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113597_ok,t113598_ok,t113599_ok,t113600_ok]
  decide +kernel
def t74591 : CertTree := (.branch false t113593 [(2,t113594),(3,t113595),(5,t113596)])
theorem t74591_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,6,8,4,5] [] [] t74591 = true := by
  dsimp only [t74591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113593_ok,t113594_ok,t113595_ok,t113596_ok]
  decide +kernel
def t74590 : CertTree := (.branch false t113589 [(2,t113590),(3,t113591),(7,t113592)])
theorem t74590_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,6,0,4,5] [] [] t74590 = true := by
  dsimp only [t74590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113589_ok,t113590_ok,t113591_ok,t113592_ok]
  decide +kernel
def t74589 : CertTree := (.branch false t113585 [(2,t113586),(5,t113587),(7,t113588)])
theorem t74589_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,6,0,4,5] [] [] t74589 = true := by
  dsimp only [t74589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113585_ok,t113586_ok,t113587_ok,t113588_ok]
  decide +kernel
def t74588 : CertTree := (.branch false t113581 [(2,t113582),(4,t113583),(5,t113584)])
theorem t74588_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,6,8,4,5] [] [] t74588 = true := by
  dsimp only [t74588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113581_ok,t113582_ok,t113583_ok,t113584_ok]
  decide +kernel
def t74587 : CertTree := (.branch false t113577 [(2,t113578),(4,t113579),(7,t113580)])
theorem t74587_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,6,0,4,5] [] [] t74587 = true := by
  dsimp only [t74587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113577_ok,t113578_ok,t113579_ok,t113580_ok]
  decide +kernel
def t74586 : CertTree := (.branch false t113573 [(2,t113574),(5,t113575),(7,t113576)])
theorem t74586_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,6,0,4,5] [] [] t74586 = true := by
  dsimp only [t74586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113573_ok,t113574_ok,t113575_ok,t113576_ok]
  decide +kernel
def t74585 : CertTree := (.branch false t113569 [(2,t113570),(3,t113571),(4,t113572)])
theorem t74585_ok : checkTreeNode 11 72 10 [1,2,0,0,0,6,8,7,4,5] [] [] t74585 = true := by
  dsimp only [t74585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113569_ok,t113570_ok,t113571_ok,t113572_ok]
  decide +kernel
def t74584 : CertTree := (.branch false t113565 [(2,t113566),(3,t113567),(6,t113568)])
theorem t74584_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,0,7,4,5] [] [] t74584 = true := by
  dsimp only [t74584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113565_ok,t113566_ok,t113567_ok,t113568_ok]
  decide +kernel
def t74583 : CertTree := (.branch false t113561 [(2,t113562),(4,t113563),(6,t113564)])
theorem t74583_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,0,7,4,5] [] [] t74583 = true := by
  dsimp only [t74583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113561_ok,t113562_ok,t113563_ok,t113564_ok]
  decide +kernel
def t74582 : CertTree := (.branch false t113557 [(2,t113558),(3,t113559),(4,t113560)])
theorem t74582_ok : checkTreeNode 11 72 10 [1,2,0,0,0,6,7,8,4,5] [] [] t74582 = true := by
  dsimp only [t74582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113557_ok,t113558_ok,t113559_ok,t113560_ok]
  decide +kernel
def t74581 : CertTree := (.branch false t113553 [(2,t113554),(3,t113555),(7,t113556)])
theorem t74581_ok : checkTreeNode 11 72 10 [1,2,0,0,8,6,7,0,4,5] [] [] t74581 = true := by
  dsimp only [t74581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113553_ok,t113554_ok,t113555_ok,t113556_ok]
  decide +kernel
def t74580 : CertTree := (.branch false t113549 [(2,t113550),(4,t113551),(7,t113552)])
theorem t74580_ok : checkTreeNode 11 72 10 [1,2,0,8,0,6,7,0,4,5] [] [] t74580 = true := by
  dsimp only [t74580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113549_ok,t113550_ok,t113551_ok,t113552_ok]
  decide +kernel
def t74579 : CertTree := (.branch false t113545 [(2,t113546),(3,t113547),(6,t113548)])
theorem t74579_ok : checkTreeNode 11 72 10 [1,2,0,0,7,6,0,8,4,5] [] [] t74579 = true := by
  dsimp only [t74579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113545_ok,t113546_ok,t113547_ok,t113548_ok]
  decide +kernel
def t74578 : CertTree := (.branch false t113541 [(2,t113542),(3,t113543),(7,t113544)])
theorem t74578_ok : checkTreeNode 11 72 10 [1,2,0,0,7,6,8,0,4,5] [] [] t74578 = true := by
  dsimp only [t74578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113541_ok,t113542_ok,t113543_ok,t113544_ok]
  decide +kernel
def t74577 : CertTree := (.branch false t113537 [(2,t113538),(6,t113539),(7,t113540)])
theorem t74577_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,0,0,4,5] [] [] t74577 = true := by
  dsimp only [t74577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113537_ok,t113538_ok,t113539_ok,t113540_ok]
  decide +kernel
def t74576 : CertTree := (.branch false t113533 [(2,t113534),(4,t113535),(6,t113536)])
theorem t74576_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,0,8,4,5] [] [] t74576 = true := by
  dsimp only [t74576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113533_ok,t113534_ok,t113535_ok,t113536_ok]
  decide +kernel
def t74575 : CertTree := (.branch false t113529 [(2,t113530),(4,t113531),(7,t113532)])
theorem t74575_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,8,0,4,5] [] [] t74575 = true := by
  dsimp only [t74575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113529_ok,t113530_ok,t113531_ok,t113532_ok]
  decide +kernel
def t74574 : CertTree := (.branch false t113525 [(2,t113526),(6,t113527),(7,t113528)])
theorem t74574_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,0,0,4,5] [] [] t74574 = true := by
  dsimp only [t74574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113525_ok,t113526_ok,t113527_ok,t113528_ok]
  decide +kernel
def t41983 : CertTree := (.advance 8 10 t74597)
theorem t41983_ok : checkTreeNode 11 72 9 [1,2,0,0,0,8,6,7,4,5] [] [] t41983 = true := by
  dsimp only [t41983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74597_ok]
  decide +kernel
def t41982 : CertTree := (.advance 8 10 t74596)
theorem t41982_ok : checkTreeNode 11 72 9 [1,2,0,0,8,0,6,7,4,5] [] [] t41982 = true := by
  dsimp only [t41982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74596_ok]
  decide +kernel
def t41981 : CertTree := (.advance 8 10 t74595)
theorem t41981_ok : checkTreeNode 11 72 9 [1,2,0,8,0,0,6,7,4,5] [] [] t41981 = true := by
  dsimp only [t41981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74595_ok]
  decide +kernel
def t41980 : CertTree := (.conflictDup 0 3 7 9)
theorem t41980_ok : checkTreeNode 11 72 9 [1,2,8,0,0,0,6,7,4,5] [] [] t41980 = true := by
  decide +kernel
def t41979 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t41979_ok : checkTreeNode 11 72 9 [1,2,0,0,0,0,6,7,4,5] [8] [] t41979 = true := by
  decide +kernel
def t41978 : CertTree := (.advance 8 10 t74594)
theorem t41978_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,6,8,4,5] [] [] t41978 = true := by
  dsimp only [t41978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74594_ok]
  decide +kernel
def t41977 : CertTree := (.advance 8 10 t74593)
theorem t41977_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,6,0,4,5] [] [] t41977 = true := by
  dsimp only [t41977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74593_ok]
  decide +kernel
def t41976 : CertTree := (.advance 8 10 t74592)
theorem t41976_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,6,0,4,5] [] [] t41976 = true := by
  dsimp only [t41976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74592_ok]
  decide +kernel
def t41975 : CertTree := (.dual 4 [(1,p 0x1321071a2108),(1,p 0x2108162108),(1,p 0x162108),(1,p 0x2108)] [])
theorem t41975_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,6,0,4,5] [] [] t41975 = true := by
  decide +kernel
def t41974 : CertTree := (.dual 10 [(1,p 0x54a41c420c3cd2c418820c2),(1,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t41974_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,6,0,4,5] [8] [] t41974 = true := by
  decide +kernel
def t41973 : CertTree := (.advance 8 10 t74591)
theorem t41973_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,6,8,4,5] [] [] t41973 = true := by
  dsimp only [t41973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74591_ok]
  decide +kernel
def t41972 : CertTree := (.advance 8 10 t74590)
theorem t41972_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,6,0,4,5] [] [] t41972 = true := by
  dsimp only [t41972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74590_ok]
  decide +kernel
def t41971 : CertTree := (.advance 8 10 t74589)
theorem t41971_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,6,0,4,5] [] [] t41971 = true := by
  dsimp only [t41971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74589_ok]
  decide +kernel
def t41970 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t41970_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,6,0,4,5] [] [] t41970 = true := by
  decide +kernel
def t41969 : CertTree := (.dual 10 [(1,p 0x54a41c88e628d2c418820c2),(1,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t41969_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,6,0,4,5] [8] [] t41969 = true := by
  decide +kernel
def t41968 : CertTree := (.advance 8 10 t74588)
theorem t41968_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,6,8,4,5] [] [] t41968 = true := by
  dsimp only [t41968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74588_ok]
  decide +kernel
def t41967 : CertTree := (.advance 8 10 t74587)
theorem t41967_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,6,0,4,5] [] [] t41967 = true := by
  dsimp only [t41967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74587_ok]
  decide +kernel
def t41966 : CertTree := (.advance 8 10 t74586)
theorem t41966_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,6,0,4,5] [] [] t41966 = true := by
  dsimp only [t41966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74586_ok]
  decide +kernel
def t41965 : CertTree := (.dual 5 [(1,p 0x54941c7962948),(3,p 0x1a294a)] [])
theorem t41965_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,6,0,4,5] [] [] t41965 = true := by
  decide +kernel
def t41964 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t41964_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,6,0,4,5] [8] [] t41964 = true := by
  decide +kernel
def t41963 : CertTree := (.advance 8 10 t74585)
theorem t41963_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,8,7,4,5] [] [] t41963 = true := by
  dsimp only [t41963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74585_ok]
  decide +kernel
def t41962 : CertTree := (.advance 8 10 t74584)
theorem t41962_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,0,7,4,5] [] [] t41962 = true := by
  dsimp only [t41962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74584_ok]
  decide +kernel
def t41961 : CertTree := (.advance 8 10 t74583)
theorem t41961_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,0,7,4,5] [] [] t41961 = true := by
  dsimp only [t41961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74583_ok]
  decide +kernel
def t41960 : CertTree := (.conflictDup 0 3 7 9)
theorem t41960_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,0,7,4,5] [] [] t41960 = true := by
  decide +kernel
def t41959 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t41959_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,0,7,4,5] [8] [] t41959 = true := by
  decide +kernel
def t41958 : CertTree := (.advance 8 10 t74582)
theorem t41958_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,7,8,4,5] [] [] t41958 = true := by
  dsimp only [t41958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74582_ok]
  decide +kernel
def t41957 : CertTree := (.advance 8 10 t74581)
theorem t41957_ok : checkTreeNode 11 72 9 [1,2,0,0,8,6,7,0,4,5] [] [] t41957 = true := by
  dsimp only [t41957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74581_ok]
  decide +kernel
def t41956 : CertTree := (.advance 8 10 t74580)
theorem t41956_ok : checkTreeNode 11 72 9 [1,2,0,8,0,6,7,0,4,5] [] [] t41956 = true := by
  dsimp only [t41956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74580_ok]
  decide +kernel
def t41955 : CertTree := (.dual 4 [(1,p 0x1321071a2108),(1,p 0x2108162108),(1,p 0x162108),(1,p 0x2108)] [])
theorem t41955_ok : checkTreeNode 11 72 9 [1,2,8,0,0,6,7,0,4,5] [] [] t41955 = true := by
  decide +kernel
def t41954 : CertTree := (.dual 10 [(1,p 0x54a41c420c3cd2c418820c2),(1,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t41954_ok : checkTreeNode 11 72 9 [1,2,0,0,0,6,7,0,4,5] [8] [] t41954 = true := by
  decide +kernel
def t41953 : CertTree := (.advance 8 10 t74579)
theorem t41953_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,0,8,4,5] [] [] t41953 = true := by
  dsimp only [t41953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74579_ok]
  decide +kernel
def t41952 : CertTree := (.advance 8 10 t74578)
theorem t41952_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,8,0,4,5] [] [] t41952 = true := by
  dsimp only [t41952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74578_ok]
  decide +kernel
def t41951 : CertTree := (.advance 8 10 t74577)
theorem t41951_ok : checkTreeNode 11 72 9 [1,2,0,8,7,6,0,0,4,5] [] [] t41951 = true := by
  dsimp only [t41951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74577_ok]
  decide +kernel
def t41950 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t41950_ok : checkTreeNode 11 72 9 [1,2,8,0,7,6,0,0,4,5] [] [] t41950 = true := by
  decide +kernel
def t41949 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t41949_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,0,0,4,5] [8] [] t41949 = true := by
  decide +kernel
def t41948 : CertTree := (.advance 8 10 t74576)
theorem t41948_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,0,8,4,5] [] [] t41948 = true := by
  dsimp only [t41948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74576_ok]
  decide +kernel
def t41947 : CertTree := (.advance 8 10 t74575)
theorem t41947_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,8,0,4,5] [] [] t41947 = true := by
  dsimp only [t41947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74575_ok]
  decide +kernel
def t41946 : CertTree := (.advance 8 10 t74574)
theorem t41946_ok : checkTreeNode 11 72 9 [1,2,0,7,8,6,0,0,4,5] [] [] t41946 = true := by
  dsimp only [t41946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74574_ok]
  decide +kernel
def t41945 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t41945_ok : checkTreeNode 11 72 9 [1,2,8,7,0,6,0,0,4,5] [] [] t41945 = true := by
  decide +kernel
def t41944 : CertTree := (.dual 10 [(1,p 0x55520e61e31482c418820c2),(1,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t41944_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,0,0,4,5] [8] [] t41944 = true := by
  decide +kernel
def t20039 : CertTree := (.branch false t41979 [(2,t41980),(3,t41981),(4,t41982),(5,t41983)])
theorem t20039_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,6,7,4,5] [] [] t20039 = true := by
  dsimp only [t20039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41979_ok,t41980_ok,t41981_ok,t41982_ok,t41983_ok]
  decide +kernel
def t20038 : CertTree := (.branch false t41974 [(2,t41975),(3,t41976),(4,t41977),(7,t41978)])
theorem t20038_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,6,0,4,5] [] [] t20038 = true := by
  dsimp only [t20038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41974_ok,t41975_ok,t41976_ok,t41977_ok,t41978_ok]
  decide +kernel
def t20037 : CertTree := (.branch false t41969 [(2,t41970),(3,t41971),(5,t41972),(7,t41973)])
theorem t20037_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,6,0,4,5] [] [] t20037 = true := by
  dsimp only [t20037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41969_ok,t41970_ok,t41971_ok,t41972_ok,t41973_ok]
  decide +kernel
def t20036 : CertTree := (.branch false t41964 [(2,t41965),(4,t41966),(5,t41967),(7,t41968)])
theorem t20036_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,6,0,4,5] [] [] t20036 = true := by
  dsimp only [t20036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41964_ok,t41965_ok,t41966_ok,t41967_ok,t41968_ok]
  decide +kernel
def t20035 : CertTree := (.conflictDup 1 3 8 10)
theorem t20035_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,6,0,4,5] [] [] t20035 = true := by
  decide +kernel
def t20034 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t20034_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,6,0,4,5] [7] [] t20034 = true := by
  decide +kernel
def t20033 : CertTree := (.branch false t41959 [(2,t41960),(3,t41961),(4,t41962),(6,t41963)])
theorem t20033_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,0,7,4,5] [] [] t20033 = true := by
  dsimp only [t20033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41959_ok,t41960_ok,t41961_ok,t41962_ok,t41963_ok]
  decide +kernel
def t20032 : CertTree := (.branch false t41954 [(2,t41955),(3,t41956),(4,t41957),(7,t41958)])
theorem t20032_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,7,0,4,5] [] [] t20032 = true := by
  dsimp only [t20032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41954_ok,t41955_ok,t41956_ok,t41957_ok,t41958_ok]
  decide +kernel
def t20031 : CertTree := (.branch false t41949 [(2,t41950),(3,t41951),(6,t41952),(7,t41953)])
theorem t20031_ok : checkTreeNode 11 72 8 [1,2,0,0,7,6,0,0,4,5] [] [] t20031 = true := by
  dsimp only [t20031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41949_ok,t41950_ok,t41951_ok,t41952_ok,t41953_ok]
  decide +kernel
def t20030 : CertTree := (.branch false t41944 [(2,t41945),(4,t41946),(6,t41947),(7,t41948)])
theorem t20030_ok : checkTreeNode 11 72 8 [1,2,0,7,0,6,0,0,4,5] [] [] t20030 = true := by
  dsimp only [t20030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41944_ok,t41945_ok,t41946_ok,t41947_ok,t41948_ok]
  decide +kernel
def t20029 : CertTree := (.conflictDup 1 3 8 10)
theorem t20029_ok : checkTreeNode 11 72 8 [1,2,7,0,0,6,0,0,4,5] [] [] t20029 = true := by
  decide +kernel
def t20028 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t20028_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,0,0,4,5] [7] [] t20028 = true := by
  decide +kernel
def t7169 : CertTree := (.branch false t20034 [(2,t20035),(3,t20036),(4,t20037),(5,t20038),(7,t20039)])
theorem t7169_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,6,0,4,5] [] [] t7169 = true := by
  dsimp only [t7169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20034_ok,t20035_ok,t20036_ok,t20037_ok,t20038_ok,t20039_ok]
  decide +kernel
def t7168 : CertTree := (.branch false t20028 [(2,t20029),(3,t20030),(4,t20031),(6,t20032),(7,t20033)])
theorem t7168_ok : checkTreeNode 11 72 7 [1,2,0,0,0,6,0,0,4,5] [] [] t7168 = true := by
  dsimp only [t7168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20028_ok,t20029_ok,t20030_ok,t20031_ok,t20032_ok,t20033_ok]
  decide +kernel
end Pure11L72
