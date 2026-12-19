import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203964 : CertTree := (.conflictDup 0 3 8 11)
theorem t203964_ok : checkTreeNode 12 85 15 [1,7,11,9,12,13,4,6,14,2,3] [] [] t203964 = true := by
  decide +kernel
def t203963 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203963_ok : checkTreeNode 12 85 15 [1,7,11,9,12,13,4,6,0,2,3] [14] [] t203963 = true := by
  decide +kernel
def t203962 : CertTree := (.conflictDup 1 3 8 10)
theorem t203962_ok : checkTreeNode 12 85 15 [1,7,9,13,12,11,4,6,14,2,3] [] [] t203962 = true := by
  decide +kernel
def t203961 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203961_ok : checkTreeNode 12 85 15 [1,7,9,13,12,11,4,6,0,2,3] [14] [] t203961 = true := by
  decide +kernel
def t191990 : CertTree := (.conflictDup 4 6 8 11)
theorem t191990_ok : checkTreeNode 12 85 14 [1,8,0,12,7,11,4,6,13,2,3] [] [] t191990 = true := by
  decide +kernel
def t191989 : CertTree := (.conflictDup 1 3 5 8)
theorem t191989_ok : checkTreeNode 12 85 14 [1,8,13,12,7,11,4,6,0,2,3] [] [] t191989 = true := by
  decide +kernel
def t191988 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191988_ok : checkTreeNode 12 85 14 [1,8,0,12,7,11,4,6,0,2,3] [13] [] t191988 = true := by
  decide +kernel
def t191987 : CertTree := (.conflictDup 3 5 8 11)
theorem t191987_ok : checkTreeNode 12 85 14 [1,8,0,11,7,12,4,6,13,2,3] [] [] t191987 = true := by
  decide +kernel
def t191986 : CertTree := (.conflictDup 0 3 5 8)
theorem t191986_ok : checkTreeNode 12 85 14 [1,8,13,11,7,12,4,6,0,2,3] [] [] t191986 = true := by
  decide +kernel
def t191985 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191985_ok : checkTreeNode 12 85 14 [1,8,0,11,7,12,4,6,0,2,3] [13] [] t191985 = true := by
  decide +kernel
def t191984 : CertTree := (.conflictDup 3 5 8 11)
theorem t191984_ok : checkTreeNode 12 85 14 [1,8,12,11,7,0,4,6,13,2,3] [] [] t191984 = true := by
  decide +kernel
def t191983 : CertTree := (.conflictDup 2 4 5 8)
theorem t191983_ok : checkTreeNode 12 85 14 [1,8,12,11,7,13,4,6,0,2,3] [] [] t191983 = true := by
  decide +kernel
def t191982 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191982_ok : checkTreeNode 12 85 14 [1,8,12,11,7,0,4,6,0,2,3] [13] [] t191982 = true := by
  decide +kernel
def t191981 : CertTree := (.conflictDup 5 7 8 10)
theorem t191981_ok : checkTreeNode 12 85 14 [1,8,0,7,12,11,4,6,13,2,3] [] [] t191981 = true := by
  decide +kernel
def t191980 : CertTree := (.conflictDup 1 3 5 8)
theorem t191980_ok : checkTreeNode 12 85 14 [1,8,13,7,12,11,4,6,0,2,3] [] [] t191980 = true := by
  decide +kernel
def t191979 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191979_ok : checkTreeNode 12 85 14 [1,8,0,7,12,11,4,6,0,2,3] [13] [] t191979 = true := by
  decide +kernel
def t191978 : CertTree := (.conflictDup 3 5 8 11)
theorem t191978_ok : checkTreeNode 12 85 14 [1,8,0,7,11,12,4,6,13,2,3] [] [] t191978 = true := by
  decide +kernel
def t191977 : CertTree := (.conflictDup 0 3 5 8)
theorem t191977_ok : checkTreeNode 12 85 14 [1,8,13,7,11,12,4,6,0,2,3] [] [] t191977 = true := by
  decide +kernel
def t191976 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191976_ok : checkTreeNode 12 85 14 [1,8,0,7,11,12,4,6,0,2,3] [13] [] t191976 = true := by
  decide +kernel
def t191975 : CertTree := (.conflictDup 3 5 8 11)
theorem t191975_ok : checkTreeNode 12 85 14 [1,8,12,7,11,0,4,6,13,2,3] [] [] t191975 = true := by
  decide +kernel
def t191974 : CertTree := (.conflictDup 0 4 4 7)
theorem t191974_ok : checkTreeNode 12 85 14 [1,8,12,7,11,13,4,6,0,2,3] [] [] t191974 = true := by
  decide +kernel
def t191973 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191973_ok : checkTreeNode 12 85 14 [1,8,12,7,11,0,4,6,0,2,3] [13] [] t191973 = true := by
  decide +kernel
def t191972 : CertTree := (.conflictDup 2 4 8 11)
theorem t191972_ok : checkTreeNode 12 85 14 [1,8,11,7,0,12,4,6,13,2,3] [] [] t191972 = true := by
  decide +kernel
def t191971 : CertTree := (.conflictDup 0 3 3 5)
theorem t191971_ok : checkTreeNode 12 85 14 [1,8,11,7,13,12,4,6,0,2,3] [] [] t191971 = true := by
  decide +kernel
def t191970 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191970_ok : checkTreeNode 12 85 14 [1,8,11,7,0,12,4,6,0,2,3] [13] [] t191970 = true := by
  decide +kernel
def t191969 : CertTree := (.conflictDup 1 3 8 10)
theorem t191969_ok : checkTreeNode 12 85 14 [1,8,7,12,11,0,4,6,13,2,3] [] [] t191969 = true := by
  decide +kernel
def t191968 : CertTree := (.conflictDup 3 5 5 8)
theorem t191968_ok : checkTreeNode 12 85 14 [1,8,7,12,11,13,4,6,0,2,3] [] [] t191968 = true := by
  decide +kernel
def t191967 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191967_ok : checkTreeNode 12 85 14 [1,8,7,12,11,0,4,6,0,2,3] [13] [] t191967 = true := by
  decide +kernel
def t191966 : CertTree := (.conflictDup 2 4 8 11)
theorem t191966_ok : checkTreeNode 12 85 14 [1,8,7,11,12,0,4,6,13,2,3] [] [] t191966 = true := by
  decide +kernel
def t191965 : CertTree := (.conflictDup 3 5 5 8)
theorem t191965_ok : checkTreeNode 12 85 14 [1,8,7,11,12,13,4,6,0,2,3] [] [] t191965 = true := by
  decide +kernel
def t191964 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191964_ok : checkTreeNode 12 85 14 [1,8,7,11,12,0,4,6,0,2,3] [13] [] t191964 = true := by
  decide +kernel
def t191963 : CertTree := (.conflictDup 4 6 7 10)
theorem t191963_ok : checkTreeNode 12 85 14 [1,7,0,11,9,12,4,6,13,2,3] [] [] t191963 = true := by
  decide +kernel
def t191962 : CertTree := (.conflictDup 1 4 4 8)
theorem t191962_ok : checkTreeNode 12 85 14 [1,7,13,11,9,12,4,6,0,2,3] [] [] t191962 = true := by
  decide +kernel
def t191961 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191961_ok : checkTreeNode 12 85 14 [1,7,0,11,9,12,4,6,0,2,3] [13] [] t191961 = true := by
  decide +kernel
def t191960 : CertTree := (.conflictDup 1 3 8 11)
theorem t191960_ok : checkTreeNode 12 85 14 [1,7,11,0,9,12,4,6,13,2,3] [] [] t191960 = true := by
  decide +kernel
def t191959 : CertTree := (.conflictDup 3 5 5 8)
theorem t191959_ok : checkTreeNode 12 85 14 [1,7,11,13,9,12,4,6,0,2,3] [] [] t191959 = true := by
  decide +kernel
def t191958 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191958_ok : checkTreeNode 12 85 14 [1,7,11,0,9,12,4,6,0,2,3] [13] [] t191958 = true := by
  decide +kernel
def t191957 : CertTree := (.conflictDup 1 3 8 11)
theorem t191957_ok : checkTreeNode 12 85 14 [1,7,11,12,9,0,4,6,13,2,3] [] [] t191957 = true := by
  decide +kernel
def t191956 : CertTree := (.conflictDup 2 4 5 8)
theorem t191956_ok : checkTreeNode 12 85 14 [1,7,11,12,9,13,4,6,0,2,3] [] [] t191956 = true := by
  decide +kernel
def t191955 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191955_ok : checkTreeNode 12 85 14 [1,7,11,12,9,0,4,6,0,2,3] [13] [] t191955 = true := by
  decide +kernel
def t191954 : CertTree := (.conflictDup 4 6 6 9)
theorem t191954_ok : checkTreeNode 12 85 14 [1,7,0,9,11,12,4,6,13,2,3] [] [] t191954 = true := by
  decide +kernel
def t191953 : CertTree := (.conflictDup 2 4 5 8)
theorem t191953_ok : checkTreeNode 12 85 14 [1,7,13,9,11,12,4,6,0,2,3] [] [] t191953 = true := by
  decide +kernel
def t191952 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191952_ok : checkTreeNode 12 85 14 [1,7,0,9,11,12,4,6,0,2,3] [13] [] t191952 = true := by
  decide +kernel
def t191951 : CertTree := (.conflictDup 1 3 8 11)
theorem t191951_ok : checkTreeNode 12 85 14 [1,7,11,9,0,12,4,6,13,2,3] [] [] t191951 = true := by
  decide +kernel
def t191950 : CertTree := (.conflictDup 3 5 5 8)
theorem t191950_ok : checkTreeNode 12 85 14 [1,7,11,9,13,12,4,6,0,2,3] [] [] t191950 = true := by
  decide +kernel
def t191949 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191949_ok : checkTreeNode 12 85 14 [1,7,11,9,0,12,4,6,0,2,3] [13] [] t191949 = true := by
  decide +kernel
def t191948 : CertTree := (.conflictDup 1 3 8 11)
theorem t191948_ok : checkTreeNode 12 85 14 [1,7,11,9,12,0,4,6,13,2,3] [] [] t191948 = true := by
  decide +kernel
def t191947 : CertTree := (.branch false t203963 [(8,t203964)])
theorem t191947_ok : checkTreeNode 12 85 14 [1,7,11,9,12,13,4,6,0,2,3] [] [] t191947 = true := by
  dsimp only [t191947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203963_ok,t203964_ok]
  decide +kernel
def t191946 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191946_ok : checkTreeNode 12 85 14 [1,7,11,9,12,0,4,6,0,2,3] [13] [] t191946 = true := by
  decide +kernel
def t191945 : CertTree := (.conflictDup 5 7 8 10)
theorem t191945_ok : checkTreeNode 12 85 14 [1,7,9,0,12,11,4,6,13,2,3] [] [] t191945 = true := by
  decide +kernel
def t191944 : CertTree := (.branch false t203961 [(8,t203962)])
theorem t191944_ok : checkTreeNode 12 85 14 [1,7,9,13,12,11,4,6,0,2,3] [] [] t191944 = true := by
  dsimp only [t191944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203961_ok,t203962_ok]
  decide +kernel
def t191943 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191943_ok : checkTreeNode 12 85 14 [1,7,9,0,12,11,4,6,0,2,3] [13] [] t191943 = true := by
  decide +kernel
def t191942 : CertTree := (.conflictDup 2 4 7 10)
theorem t191942_ok : checkTreeNode 12 85 14 [1,7,9,12,11,0,4,6,13,2,3] [] [] t191942 = true := by
  decide +kernel
def t191941 : CertTree := (.conflictDup 3 5 5 8)
theorem t191941_ok : checkTreeNode 12 85 14 [1,7,9,12,11,13,4,6,0,2,3] [] [] t191941 = true := by
  decide +kernel
def t191940 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191940_ok : checkTreeNode 12 85 14 [1,7,9,12,11,0,4,6,0,2,3] [13] [] t191940 = true := by
  decide +kernel
def t191939 : CertTree := (.conflictDup 0 4 6 11)
theorem t191939_ok : checkTreeNode 12 85 14 [1,7,9,11,12,0,4,6,13,2,3] [] [] t191939 = true := by
  decide +kernel
def t191938 : CertTree := (.conflictDup 3 5 5 8)
theorem t191938_ok : checkTreeNode 12 85 14 [1,7,9,11,12,13,4,6,0,2,3] [] [] t191938 = true := by
  decide +kernel
def t191937 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191937_ok : checkTreeNode 12 85 14 [1,7,9,11,12,0,4,6,0,2,3] [13] [] t191937 = true := by
  decide +kernel
def t167847 : CertTree := (.conflictDup 4 6 7 9)
theorem t167847_ok : checkTreeNode 12 85 13 [1,8,0,0,7,11,4,6,12,2,3] [] [] t167847 = true := by
  decide +kernel
def t167846 : CertTree := (.branch false t191988 [(2,t191989),(8,t191990)])
theorem t167846_ok : checkTreeNode 12 85 13 [1,8,0,12,7,11,4,6,0,2,3] [] [] t167846 = true := by
  dsimp only [t167846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191988_ok,t191989_ok,t191990_ok]
  decide +kernel
def t167845 : CertTree := (.conflictDup 0 3 5 8)
theorem t167845_ok : checkTreeNode 12 85 13 [1,8,12,0,7,11,4,6,0,2,3] [] [] t167845 = true := by
  decide +kernel
def t167844 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t167844_ok : checkTreeNode 12 85 13 [1,8,0,0,7,11,4,6,0,2,3] [12] [] t167844 = true := by
  decide +kernel
def t167843 : CertTree := (.conflictDup 3 5 7 9)
theorem t167843_ok : checkTreeNode 12 85 13 [1,8,0,11,7,0,4,6,12,2,3] [] [] t167843 = true := by
  decide +kernel
def t167842 : CertTree := (.branch false t191985 [(2,t191986),(8,t191987)])
theorem t167842_ok : checkTreeNode 12 85 13 [1,8,0,11,7,12,4,6,0,2,3] [] [] t167842 = true := by
  dsimp only [t167842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191985_ok,t191986_ok,t191987_ok]
  decide +kernel
def t167841 : CertTree := (.branch false t191982 [(5,t191983),(8,t191984)])
theorem t167841_ok : checkTreeNode 12 85 13 [1,8,12,11,7,0,4,6,0,2,3] [] [] t167841 = true := by
  dsimp only [t167841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191982_ok,t191983_ok,t191984_ok]
  decide +kernel
def t167840 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t167840_ok : checkTreeNode 12 85 13 [1,8,0,11,7,0,4,6,0,2,3] [12] [] t167840 = true := by
  decide +kernel
def t167839 : CertTree := (.conflictDup 0 3 7 10)
theorem t167839_ok : checkTreeNode 12 85 13 [1,8,11,0,7,0,4,6,12,2,3] [] [] t167839 = true := by
  decide +kernel
def t167838 : CertTree := (.conflictDup 1 3 4 6)
theorem t167838_ok : checkTreeNode 12 85 13 [1,8,11,0,7,12,4,6,0,2,3] [] [] t167838 = true := by
  decide +kernel
def t167837 : CertTree := (.conflictDup 1 3 3 5)
theorem t167837_ok : checkTreeNode 12 85 13 [1,8,11,12,7,0,4,6,0,2,3] [] [] t167837 = true := by
  decide +kernel
def t167836 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t167836_ok : checkTreeNode 12 85 13 [1,8,11,0,7,0,4,6,0,2,3] [12] [] t167836 = true := by
  decide +kernel
def t167835 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t167835_ok : checkTreeNode 12 85 13 [1,8,0,7,0,11,4,6,12,2,3] [] [] t167835 = true := by
  decide +kernel
def t167834 : CertTree := (.branch false t191979 [(2,t191980),(8,t191981)])
theorem t167834_ok : checkTreeNode 12 85 13 [1,8,0,7,12,11,4,6,0,2,3] [] [] t167834 = true := by
  dsimp only [t167834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191979_ok,t191980_ok,t191981_ok]
  decide +kernel
def t167833 : CertTree := (.conflictDup 0 3 5 8)
theorem t167833_ok : checkTreeNode 12 85 13 [1,8,12,7,0,11,4,6,0,2,3] [] [] t167833 = true := by
  decide +kernel
def t167832 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167832_ok : checkTreeNode 12 85 13 [1,8,0,7,0,11,4,6,0,2,3] [12] [] t167832 = true := by
  decide +kernel
def t167831 : CertTree := (.conflictDup 3 5 7 9)
theorem t167831_ok : checkTreeNode 12 85 13 [1,8,0,7,11,0,4,6,12,2,3] [] [] t167831 = true := by
  decide +kernel
def t167830 : CertTree := (.branch false t191976 [(2,t191977),(8,t191978)])
theorem t167830_ok : checkTreeNode 12 85 13 [1,8,0,7,11,12,4,6,0,2,3] [] [] t167830 = true := by
  dsimp only [t167830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191976_ok,t191977_ok,t191978_ok]
  decide +kernel
def t167829 : CertTree := (.branch false t191973 [(5,t191974),(8,t191975)])
theorem t167829_ok : checkTreeNode 12 85 13 [1,8,12,7,11,0,4,6,0,2,3] [] [] t167829 = true := by
  dsimp only [t167829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191973_ok,t191974_ok,t191975_ok]
  decide +kernel
def t167828 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t167828_ok : checkTreeNode 12 85 13 [1,8,0,7,11,0,4,6,0,2,3] [12] [] t167828 = true := by
  decide +kernel
def t167827 : CertTree := (.conflictDup 0 3 7 10)
theorem t167827_ok : checkTreeNode 12 85 13 [1,8,11,7,0,0,4,6,12,2,3] [] [] t167827 = true := by
  decide +kernel
def t167826 : CertTree := (.branch false t191970 [(4,t191971),(8,t191972)])
theorem t167826_ok : checkTreeNode 12 85 13 [1,8,11,7,0,12,4,6,0,2,3] [] [] t167826 = true := by
  dsimp only [t167826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191970_ok,t191971_ok,t191972_ok]
  decide +kernel
def t167825 : CertTree := (.conflictDup 1 3 3 5)
theorem t167825_ok : checkTreeNode 12 85 13 [1,8,11,7,12,0,4,6,0,2,3] [] [] t167825 = true := by
  decide +kernel
def t167824 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t167824_ok : checkTreeNode 12 85 13 [1,8,11,7,0,0,4,6,0,2,3] [12] [] t167824 = true := by
  decide +kernel
def t167823 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t167823_ok : checkTreeNode 12 85 13 [1,8,7,0,11,0,4,6,12,2,3] [] [] t167823 = true := by
  decide +kernel
def t167822 : CertTree := (.conflictDup 0 3 5 7)
theorem t167822_ok : checkTreeNode 12 85 13 [1,8,7,0,11,12,4,6,0,2,3] [] [] t167822 = true := by
  decide +kernel
def t167821 : CertTree := (.branch false t191967 [(5,t191968),(8,t191969)])
theorem t167821_ok : checkTreeNode 12 85 13 [1,8,7,12,11,0,4,6,0,2,3] [] [] t167821 = true := by
  dsimp only [t167821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191967_ok,t191968_ok,t191969_ok]
  decide +kernel
def t167820 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t167820_ok : checkTreeNode 12 85 13 [1,8,7,0,11,0,4,6,0,2,3] [12] [] t167820 = true := by
  decide +kernel
def t167819 : CertTree := (.conflictDup 2 4 7 9)
theorem t167819_ok : checkTreeNode 12 85 13 [1,8,7,11,0,0,4,6,12,2,3] [] [] t167819 = true := by
  decide +kernel
def t167818 : CertTree := (.conflictDup 0 3 5 7)
theorem t167818_ok : checkTreeNode 12 85 13 [1,8,7,11,0,12,4,6,0,2,3] [] [] t167818 = true := by
  decide +kernel
def t167817 : CertTree := (.branch false t191964 [(5,t191965),(8,t191966)])
theorem t167817_ok : checkTreeNode 12 85 13 [1,8,7,11,12,0,4,6,0,2,3] [] [] t167817 = true := by
  dsimp only [t167817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191964_ok,t191965_ok,t191966_ok]
  decide +kernel
def t167816 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t167816_ok : checkTreeNode 12 85 13 [1,8,7,11,0,0,4,6,0,2,3] [12] [] t167816 = true := by
  decide +kernel
def t167815 : CertTree := (.conflictDup 4 6 7 10)
theorem t167815_ok : checkTreeNode 12 85 13 [1,7,0,0,9,11,4,6,12,2,3] [] [] t167815 = true := by
  decide +kernel
def t167814 : CertTree := (.conflictDup 3 5 5 8)
theorem t167814_ok : checkTreeNode 12 85 13 [1,7,0,12,9,11,4,6,0,2,3] [] [] t167814 = true := by
  decide +kernel
def t167813 : CertTree := (.conflictDup 0 3 4 6)
theorem t167813_ok : checkTreeNode 12 85 13 [1,7,12,0,9,11,4,6,0,2,3] [] [] t167813 = true := by
  decide +kernel
def t167812 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t167812_ok : checkTreeNode 12 85 13 [1,7,0,0,9,11,4,6,0,2,3] [12] [] t167812 = true := by
  decide +kernel
def t167811 : CertTree := (.conflictDup 3 5 7 10)
theorem t167811_ok : checkTreeNode 12 85 13 [1,7,0,11,9,0,4,6,12,2,3] [] [] t167811 = true := by
  decide +kernel
def t167810 : CertTree := (.branch false t191961 [(2,t191962),(8,t191963)])
theorem t167810_ok : checkTreeNode 12 85 13 [1,7,0,11,9,12,4,6,0,2,3] [] [] t167810 = true := by
  dsimp only [t167810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191961_ok,t191962_ok,t191963_ok]
  decide +kernel
def t167809 : CertTree := (.conflictDup 0 3 3 5)
theorem t167809_ok : checkTreeNode 12 85 13 [1,7,12,11,9,0,4,6,0,2,3] [] [] t167809 = true := by
  decide +kernel
def t167808 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t167808_ok : checkTreeNode 12 85 13 [1,7,0,11,9,0,4,6,0,2,3] [12] [] t167808 = true := by
  decide +kernel
def t167807 : CertTree := (.conflictDup 1 3 7 9)
theorem t167807_ok : checkTreeNode 12 85 13 [1,7,11,0,9,0,4,6,12,2,3] [] [] t167807 = true := by
  decide +kernel
def t167806 : CertTree := (.branch false t191958 [(3,t191959),(8,t191960)])
theorem t167806_ok : checkTreeNode 12 85 13 [1,7,11,0,9,12,4,6,0,2,3] [] [] t167806 = true := by
  dsimp only [t167806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191958_ok,t191959_ok,t191960_ok]
  decide +kernel
def t167805 : CertTree := (.branch false t191955 [(5,t191956),(8,t191957)])
theorem t167805_ok : checkTreeNode 12 85 13 [1,7,11,12,9,0,4,6,0,2,3] [] [] t167805 = true := by
  dsimp only [t167805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191955_ok,t191956_ok,t191957_ok]
  decide +kernel
def t167804 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t167804_ok : checkTreeNode 12 85 13 [1,7,11,0,9,0,4,6,0,2,3] [12] [] t167804 = true := by
  decide +kernel
def t167803 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t167803_ok : checkTreeNode 12 85 13 [1,7,0,9,0,11,4,6,12,2,3] [] [] t167803 = true := by
  decide +kernel
def t167802 : CertTree := (.conflictDup 3 5 5 8)
theorem t167802_ok : checkTreeNode 12 85 13 [1,7,0,9,12,11,4,6,0,2,3] [] [] t167802 = true := by
  decide +kernel
def t167801 : CertTree := (.conflictDup 2 4 5 8)
theorem t167801_ok : checkTreeNode 12 85 13 [1,7,12,9,0,11,4,6,0,2,3] [] [] t167801 = true := by
  decide +kernel
def t167800 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167800_ok : checkTreeNode 12 85 13 [1,7,0,9,0,11,4,6,0,2,3] [12] [] t167800 = true := by
  decide +kernel
def t167799 : CertTree := (.conflictDup 3 5 7 10)
theorem t167799_ok : checkTreeNode 12 85 13 [1,7,0,9,11,0,4,6,12,2,3] [] [] t167799 = true := by
  decide +kernel
def t167798 : CertTree := (.branch false t191952 [(2,t191953),(8,t191954)])
theorem t167798_ok : checkTreeNode 12 85 13 [1,7,0,9,11,12,4,6,0,2,3] [] [] t167798 = true := by
  dsimp only [t167798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191952_ok,t191953_ok,t191954_ok]
  decide +kernel
def t167797 : CertTree := (.conflictDup 0 3 3 5)
theorem t167797_ok : checkTreeNode 12 85 13 [1,7,12,9,11,0,4,6,0,2,3] [] [] t167797 = true := by
  decide +kernel
def t167796 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t167796_ok : checkTreeNode 12 85 13 [1,7,0,9,11,0,4,6,0,2,3] [12] [] t167796 = true := by
  decide +kernel
def t167795 : CertTree := (.conflictDup 2 4 7 10)
theorem t167795_ok : checkTreeNode 12 85 13 [1,7,11,9,0,0,4,6,12,2,3] [] [] t167795 = true := by
  decide +kernel
def t167794 : CertTree := (.branch false t191949 [(4,t191950),(8,t191951)])
theorem t167794_ok : checkTreeNode 12 85 13 [1,7,11,9,0,12,4,6,0,2,3] [] [] t167794 = true := by
  dsimp only [t167794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191949_ok,t191950_ok,t191951_ok]
  decide +kernel
def t167793 : CertTree := (.branch false t191946 [(5,t191947),(8,t191948)])
theorem t167793_ok : checkTreeNode 12 85 13 [1,7,11,9,12,0,4,6,0,2,3] [] [] t167793 = true := by
  dsimp only [t167793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191946_ok,t191947_ok,t191948_ok]
  decide +kernel
def t167792 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t167792_ok : checkTreeNode 12 85 13 [1,7,11,9,0,0,4,6,0,2,3] [12] [] t167792 = true := by
  decide +kernel
def t167791 : CertTree := (.conflictDup 0 3 8 11)
theorem t167791_ok : checkTreeNode 12 85 13 [1,7,9,0,0,11,4,6,12,2,3] [] [] t167791 = true := by
  decide +kernel
def t167790 : CertTree := (.branch false t191943 [(3,t191944),(8,t191945)])
theorem t167790_ok : checkTreeNode 12 85 13 [1,7,9,0,12,11,4,6,0,2,3] [] [] t167790 = true := by
  dsimp only [t167790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191943_ok,t191944_ok,t191945_ok]
  decide +kernel
def t167789 : CertTree := (.conflictDup 2 4 5 8)
theorem t167789_ok : checkTreeNode 12 85 13 [1,7,9,12,0,11,4,6,0,2,3] [] [] t167789 = true := by
  decide +kernel
def t167788 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t167788_ok : checkTreeNode 12 85 13 [1,7,9,0,0,11,4,6,0,2,3] [12] [] t167788 = true := by
  decide +kernel
def t167787 : CertTree := (.conflictDup 0 3 8 11)
theorem t167787_ok : checkTreeNode 12 85 13 [1,7,9,0,11,0,4,6,12,2,3] [] [] t167787 = true := by
  decide +kernel
def t167786 : CertTree := (.conflictDup 1 3 5 7)
theorem t167786_ok : checkTreeNode 12 85 13 [1,7,9,0,11,12,4,6,0,2,3] [] [] t167786 = true := by
  decide +kernel
def t167785 : CertTree := (.branch false t191940 [(5,t191941),(8,t191942)])
theorem t167785_ok : checkTreeNode 12 85 13 [1,7,9,12,11,0,4,6,0,2,3] [] [] t167785 = true := by
  dsimp only [t167785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191940_ok,t191941_ok,t191942_ok]
  decide +kernel
def t167784 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t167784_ok : checkTreeNode 12 85 13 [1,7,9,0,11,0,4,6,0,2,3] [12] [] t167784 = true := by
  decide +kernel
def t167783 : CertTree := (.conflictDup 0 3 8 11)
theorem t167783_ok : checkTreeNode 12 85 13 [1,7,9,11,0,0,4,6,12,2,3] [] [] t167783 = true := by
  decide +kernel
def t167782 : CertTree := (.conflictDup 1 3 5 7)
theorem t167782_ok : checkTreeNode 12 85 13 [1,7,9,11,0,12,4,6,0,2,3] [] [] t167782 = true := by
  decide +kernel
def t167781 : CertTree := (.branch false t191937 [(5,t191938),(8,t191939)])
theorem t167781_ok : checkTreeNode 12 85 13 [1,7,9,11,12,0,4,6,0,2,3] [] [] t167781 = true := by
  dsimp only [t167781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191937_ok,t191938_ok,t191939_ok]
  decide +kernel
def t167780 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t167780_ok : checkTreeNode 12 85 13 [1,7,9,11,0,0,4,6,0,2,3] [12] [] t167780 = true := by
  decide +kernel
def t132201 : CertTree := (.conflictDup 4 6 8 11)
theorem t132201_ok : checkTreeNode 12 85 12 [1,0,8,0,7,9,4,6,11,2,3] [] [] t132201 = true := by
  decide +kernel
def t132200 : CertTree := (.conflictDup 2 4 5 8)
theorem t132200_ok : checkTreeNode 12 85 12 [1,0,8,11,7,9,4,6,0,2,3] [] [] t132200 = true := by
  decide +kernel
def t132199 : CertTree := (.conflictDup 1 3 5 8)
theorem t132199_ok : checkTreeNode 12 85 12 [1,11,8,0,7,9,4,6,0,2,3] [] [] t132199 = true := by
  decide +kernel
def t132198 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t132198_ok : checkTreeNode 12 85 12 [1,0,8,0,7,9,4,6,0,2,3] [11] [] t132198 = true := by
  decide +kernel
def t132197 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t132197_ok : checkTreeNode 12 85 12 [1,8,0,0,7,0,4,6,11,2,3] [] [] t132197 = true := by
  decide +kernel
def t132196 : CertTree := (.branch false t167844 [(2,t167845),(3,t167846),(8,t167847)])
theorem t132196_ok : checkTreeNode 12 85 12 [1,8,0,0,7,11,4,6,0,2,3] [] [] t132196 = true := by
  dsimp only [t132196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167844_ok,t167845_ok,t167846_ok,t167847_ok]
  decide +kernel
def t132195 : CertTree := (.branch false t167840 [(2,t167841),(5,t167842),(8,t167843)])
theorem t132195_ok : checkTreeNode 12 85 12 [1,8,0,11,7,0,4,6,0,2,3] [] [] t132195 = true := by
  dsimp only [t132195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167840_ok,t167841_ok,t167842_ok,t167843_ok]
  decide +kernel
def t132194 : CertTree := (.branch false t167836 [(3,t167837),(5,t167838),(8,t167839)])
theorem t132194_ok : checkTreeNode 12 85 12 [1,8,11,0,7,0,4,6,0,2,3] [] [] t132194 = true := by
  dsimp only [t132194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167836_ok,t167837_ok,t167838_ok,t167839_ok]
  decide +kernel
def t132193 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t132193_ok : checkTreeNode 12 85 12 [1,8,0,0,7,0,4,6,0,2,3] [11] [] t132193 = true := by
  decide +kernel
def t132192 : CertTree := (.conflictDup 5 7 8 10)
theorem t132192_ok : checkTreeNode 12 85 12 [1,0,8,7,0,9,4,6,11,2,3] [] [] t132192 = true := by
  decide +kernel
def t132191 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t132191_ok : checkTreeNode 12 85 12 [1,0,8,7,11,9,4,6,0,2,3] [] [] t132191 = true := by
  decide +kernel
def t132190 : CertTree := (.conflictDup 1 3 5 8)
theorem t132190_ok : checkTreeNode 12 85 12 [1,11,8,7,0,9,4,6,0,2,3] [] [] t132190 = true := by
  decide +kernel
def t132189 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t132189_ok : checkTreeNode 12 85 12 [1,0,8,7,0,9,4,6,0,2,3] [11] [] t132189 = true := by
  decide +kernel
def t132188 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t132188_ok : checkTreeNode 12 85 12 [1,8,0,7,0,0,4,6,11,2,3] [] [] t132188 = true := by
  decide +kernel
def t132187 : CertTree := (.branch false t167832 [(2,t167833),(4,t167834),(8,t167835)])
theorem t132187_ok : checkTreeNode 12 85 12 [1,8,0,7,0,11,4,6,0,2,3] [] [] t132187 = true := by
  dsimp only [t132187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167832_ok,t167833_ok,t167834_ok,t167835_ok]
  decide +kernel
def t132186 : CertTree := (.branch false t167828 [(2,t167829),(5,t167830),(8,t167831)])
theorem t132186_ok : checkTreeNode 12 85 12 [1,8,0,7,11,0,4,6,0,2,3] [] [] t132186 = true := by
  dsimp only [t132186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167828_ok,t167829_ok,t167830_ok,t167831_ok]
  decide +kernel
def t132185 : CertTree := (.branch false t167824 [(4,t167825),(5,t167826),(8,t167827)])
theorem t132185_ok : checkTreeNode 12 85 12 [1,8,11,7,0,0,4,6,0,2,3] [] [] t132185 = true := by
  dsimp only [t132185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167824_ok,t167825_ok,t167826_ok,t167827_ok]
  decide +kernel
def t132184 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t132184_ok : checkTreeNode 12 85 12 [1,8,0,7,0,0,4,6,0,2,3] [11] [] t132184 = true := by
  decide +kernel
def t132183 : CertTree := (.conflictDup 5 7 8 10)
theorem t132183_ok : checkTreeNode 12 85 12 [1,0,7,0,8,9,4,6,11,2,3] [] [] t132183 = true := by
  decide +kernel
def t132182 : CertTree := (.conflictDup 3 5 5 8)
theorem t132182_ok : checkTreeNode 12 85 12 [1,0,7,11,8,9,4,6,0,2,3] [] [] t132182 = true := by
  decide +kernel
def t132181 : CertTree := (.conflictDup 0 3 5 8)
theorem t132181_ok : checkTreeNode 12 85 12 [1,11,7,0,8,9,4,6,0,2,3] [] [] t132181 = true := by
  decide +kernel
def t132180 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t132180_ok : checkTreeNode 12 85 12 [1,0,7,0,8,9,4,6,0,2,3] [11] [] t132180 = true := by
  decide +kernel
def t132179 : CertTree := (.conflictDup 5 7 8 10)
theorem t132179_ok : checkTreeNode 12 85 12 [1,0,7,8,0,9,4,6,11,2,3] [] [] t132179 = true := by
  decide +kernel
def t132178 : CertTree := (.conflictDup 3 5 5 8)
theorem t132178_ok : checkTreeNode 12 85 12 [1,0,7,8,11,9,4,6,0,2,3] [] [] t132178 = true := by
  decide +kernel
def t132177 : CertTree := (.conflictDup 0 3 5 8)
theorem t132177_ok : checkTreeNode 12 85 12 [1,11,7,8,0,9,4,6,0,2,3] [] [] t132177 = true := by
  decide +kernel
def t132176 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t132176_ok : checkTreeNode 12 85 12 [1,0,7,8,0,9,4,6,0,2,3] [11] [] t132176 = true := by
  decide +kernel
def t132175 : CertTree := (.conflictDup 0 3 8 11)
theorem t132175_ok : checkTreeNode 12 85 12 [1,8,7,0,0,0,4,6,11,2,3] [] [] t132175 = true := by
  decide +kernel
def t132174 : CertTree := (.conflictDup 1 3 5 7)
theorem t132174_ok : checkTreeNode 12 85 12 [1,8,7,0,0,11,4,6,0,2,3] [] [] t132174 = true := by
  decide +kernel
def t132173 : CertTree := (.branch false t167820 [(3,t167821),(5,t167822),(8,t167823)])
theorem t132173_ok : checkTreeNode 12 85 12 [1,8,7,0,11,0,4,6,0,2,3] [] [] t132173 = true := by
  dsimp only [t132173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167820_ok,t167821_ok,t167822_ok,t167823_ok]
  decide +kernel
def t132172 : CertTree := (.branch false t167816 [(4,t167817),(5,t167818),(8,t167819)])
theorem t132172_ok : checkTreeNode 12 85 12 [1,8,7,11,0,0,4,6,0,2,3] [] [] t132172 = true := by
  dsimp only [t132172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167816_ok,t167817_ok,t167818_ok,t167819_ok]
  decide +kernel
def t132171 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t132171_ok : checkTreeNode 12 85 12 [1,8,7,0,0,0,4,6,0,2,3] [11] [] t132171 = true := by
  decide +kernel
def t132170 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t132170_ok : checkTreeNode 12 85 12 [1,7,0,0,9,0,4,6,11,2,3] [] [] t132170 = true := by
  decide +kernel
def t132169 : CertTree := (.branch false t167812 [(2,t167813),(3,t167814),(8,t167815)])
theorem t132169_ok : checkTreeNode 12 85 12 [1,7,0,0,9,11,4,6,0,2,3] [] [] t132169 = true := by
  dsimp only [t132169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167812_ok,t167813_ok,t167814_ok,t167815_ok]
  decide +kernel
def t132168 : CertTree := (.branch false t167808 [(2,t167809),(5,t167810),(8,t167811)])
theorem t132168_ok : checkTreeNode 12 85 12 [1,7,0,11,9,0,4,6,0,2,3] [] [] t132168 = true := by
  dsimp only [t132168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167808_ok,t167809_ok,t167810_ok,t167811_ok]
  decide +kernel
def t132167 : CertTree := (.branch false t167804 [(3,t167805),(5,t167806),(8,t167807)])
theorem t132167_ok : checkTreeNode 12 85 12 [1,7,11,0,9,0,4,6,0,2,3] [] [] t132167 = true := by
  dsimp only [t132167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167804_ok,t167805_ok,t167806_ok,t167807_ok]
  decide +kernel
def t132166 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t132166_ok : checkTreeNode 12 85 12 [1,7,0,0,9,0,4,6,0,2,3] [11] [] t132166 = true := by
  decide +kernel
def t132165 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t132165_ok : checkTreeNode 12 85 12 [1,7,0,9,0,0,4,6,11,2,3] [] [] t132165 = true := by
  decide +kernel
def t132164 : CertTree := (.branch false t167800 [(2,t167801),(4,t167802),(8,t167803)])
theorem t132164_ok : checkTreeNode 12 85 12 [1,7,0,9,0,11,4,6,0,2,3] [] [] t132164 = true := by
  dsimp only [t132164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167800_ok,t167801_ok,t167802_ok,t167803_ok]
  decide +kernel
def t132163 : CertTree := (.branch false t167796 [(2,t167797),(5,t167798),(8,t167799)])
theorem t132163_ok : checkTreeNode 12 85 12 [1,7,0,9,11,0,4,6,0,2,3] [] [] t132163 = true := by
  dsimp only [t132163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167796_ok,t167797_ok,t167798_ok,t167799_ok]
  decide +kernel
def t132162 : CertTree := (.branch false t167792 [(4,t167793),(5,t167794),(8,t167795)])
theorem t132162_ok : checkTreeNode 12 85 12 [1,7,11,9,0,0,4,6,0,2,3] [] [] t132162 = true := by
  dsimp only [t132162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167792_ok,t167793_ok,t167794_ok,t167795_ok]
  decide +kernel
def t132161 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t132161_ok : checkTreeNode 12 85 12 [1,7,0,9,0,0,4,6,0,2,3] [11] [] t132161 = true := by
  decide +kernel
def t132160 : CertTree := (.conflictDup 1 3 8 11)
theorem t132160_ok : checkTreeNode 12 85 12 [1,7,9,0,0,0,4,6,11,2,3] [] [] t132160 = true := by
  decide +kernel
def t132159 : CertTree := (.branch false t167788 [(3,t167789),(4,t167790),(8,t167791)])
theorem t132159_ok : checkTreeNode 12 85 12 [1,7,9,0,0,11,4,6,0,2,3] [] [] t132159 = true := by
  dsimp only [t132159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167788_ok,t167789_ok,t167790_ok,t167791_ok]
  decide +kernel
def t132158 : CertTree := (.branch false t167784 [(3,t167785),(5,t167786),(8,t167787)])
theorem t132158_ok : checkTreeNode 12 85 12 [1,7,9,0,11,0,4,6,0,2,3] [] [] t132158 = true := by
  dsimp only [t132158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167784_ok,t167785_ok,t167786_ok,t167787_ok]
  decide +kernel
def t132157 : CertTree := (.branch false t167780 [(4,t167781),(5,t167782),(8,t167783)])
theorem t132157_ok : checkTreeNode 12 85 12 [1,7,9,11,0,0,4,6,0,2,3] [] [] t132157 = true := by
  dsimp only [t132157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167780_ok,t167781_ok,t167782_ok,t167783_ok]
  decide +kernel
def t132156 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t132156_ok : checkTreeNode 12 85 12 [1,7,9,0,0,0,4,6,0,2,3] [11] [] t132156 = true := by
  decide +kernel
def t93861 : CertTree := (.branch false t132198 [(1,t132199),(3,t132200),(8,t132201)])
theorem t93861_ok : checkTreeNode 12 85 11 [1,0,8,0,7,9,4,6,0,2,3] [] [] t93861 = true := by
  dsimp only [t93861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132198_ok,t132199_ok,t132200_ok,t132201_ok]
  decide +kernel
def t93860 : CertTree := (.branch false t132193 [(2,t132194),(3,t132195),(5,t132196),(8,t132197)])
theorem t93860_ok : checkTreeNode 12 85 11 [1,8,0,0,7,0,4,6,0,2,3] [] [] t93860 = true := by
  dsimp only [t93860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132193_ok,t132194_ok,t132195_ok,t132196_ok,t132197_ok]
  decide +kernel
def t93859 : CertTree := (.branch false t132189 [(1,t132190),(4,t132191),(8,t132192)])
theorem t93859_ok : checkTreeNode 12 85 11 [1,0,8,7,0,9,4,6,0,2,3] [] [] t93859 = true := by
  dsimp only [t93859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132189_ok,t132190_ok,t132191_ok,t132192_ok]
  decide +kernel
def t93858 : CertTree := (.branch false t132184 [(2,t132185),(4,t132186),(5,t132187),(8,t132188)])
theorem t93858_ok : checkTreeNode 12 85 11 [1,8,0,7,0,0,4,6,0,2,3] [] [] t93858 = true := by
  dsimp only [t93858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132184_ok,t132185_ok,t132186_ok,t132187_ok,t132188_ok]
  decide +kernel
def t93857 : CertTree := (.branch false t132180 [(1,t132181),(3,t132182),(8,t132183)])
theorem t93857_ok : checkTreeNode 12 85 11 [1,0,7,0,8,9,4,6,0,2,3] [] [] t93857 = true := by
  dsimp only [t93857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132180_ok,t132181_ok,t132182_ok,t132183_ok]
  decide +kernel
def t93856 : CertTree := (.branch false t132176 [(1,t132177),(4,t132178),(8,t132179)])
theorem t93856_ok : checkTreeNode 12 85 11 [1,0,7,8,0,9,4,6,0,2,3] [] [] t93856 = true := by
  dsimp only [t93856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132176_ok,t132177_ok,t132178_ok,t132179_ok]
  decide +kernel
def t93855 : CertTree := (.branch false t132171 [(3,t132172),(4,t132173),(5,t132174),(8,t132175)])
theorem t93855_ok : checkTreeNode 12 85 11 [1,8,7,0,0,0,4,6,0,2,3] [] [] t93855 = true := by
  dsimp only [t93855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132171_ok,t132172_ok,t132173_ok,t132174_ok,t132175_ok]
  decide +kernel
def t93854 : CertTree := (.branch false t132166 [(2,t132167),(3,t132168),(5,t132169),(8,t132170)])
theorem t93854_ok : checkTreeNode 12 85 11 [1,7,0,0,9,0,4,6,0,2,3] [] [] t93854 = true := by
  dsimp only [t93854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132166_ok,t132167_ok,t132168_ok,t132169_ok,t132170_ok]
  decide +kernel
def t93853 : CertTree := (.branch false t132161 [(2,t132162),(4,t132163),(5,t132164),(8,t132165)])
theorem t93853_ok : checkTreeNode 12 85 11 [1,7,0,9,0,0,4,6,0,2,3] [] [] t93853 = true := by
  dsimp only [t93853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132161_ok,t132162_ok,t132163_ok,t132164_ok,t132165_ok]
  decide +kernel
def t93852 : CertTree := (.branch false t132156 [(3,t132157),(4,t132158),(5,t132159),(8,t132160)])
theorem t93852_ok : checkTreeNode 12 85 11 [1,7,9,0,0,0,4,6,0,2,3] [] [] t93852 = true := by
  dsimp only [t93852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132156_ok,t132157_ok,t132158_ok,t132159_ok,t132160_ok]
  decide +kernel
def t57131 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57131_ok : checkTreeNode 12 85 10 [1,0,8,0,7,0,4,6,9,2,3] [] [] t57131 = true := by
  decide +kernel
def t57130 : CertTree := (.advance 6 8 t93861)
theorem t57130_ok : checkTreeNode 12 85 10 [1,0,8,0,7,9,4,6,0,2,3] [] [] t57130 = true := by
  dsimp only [t57130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93861_ok]
  decide +kernel
def t57129 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57129_ok : checkTreeNode 12 85 10 [1,0,8,9,7,0,4,6,0,2,3] [] [] t57129 = true := by
  decide +kernel
def t57128 : CertTree := (.conflictDup 0 2 6 8)
theorem t57128_ok : checkTreeNode 12 85 10 [1,9,8,0,7,0,4,6,0,2,3] [] [] t57128 = true := by
  decide +kernel
def t57127 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57127_ok : checkTreeNode 12 85 10 [1,0,8,0,7,0,4,6,0,2,3] [9] [] t57127 = true := by
  decide +kernel
def t57126 : CertTree := (.advance 6 8 t93860)
theorem t57126_ok : checkTreeNode 12 85 10 [1,8,0,0,7,0,4,6,0,2,3] [] [] t57126 = true := by
  dsimp only [t57126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93860_ok]
  decide +kernel
def t57125 : CertTree := (.conflictDup 2 4 7 9)
theorem t57125_ok : checkTreeNode 12 85 10 [1,0,8,7,0,0,4,6,9,2,3] [] [] t57125 = true := by
  decide +kernel
def t57124 : CertTree := (.advance 6 8 t93859)
theorem t57124_ok : checkTreeNode 12 85 10 [1,0,8,7,0,9,4,6,0,2,3] [] [] t57124 = true := by
  dsimp only [t57124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93859_ok]
  decide +kernel
def t57123 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57123_ok : checkTreeNode 12 85 10 [1,0,8,7,9,0,4,6,0,2,3] [] [] t57123 = true := by
  decide +kernel
def t57122 : CertTree := (.conflictDup 0 2 6 8)
theorem t57122_ok : checkTreeNode 12 85 10 [1,9,8,7,0,0,4,6,0,2,3] [] [] t57122 = true := by
  decide +kernel
def t57121 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t57121_ok : checkTreeNode 12 85 10 [1,0,8,7,0,0,4,6,0,2,3] [9] [] t57121 = true := by
  decide +kernel
def t57120 : CertTree := (.advance 6 8 t93858)
theorem t57120_ok : checkTreeNode 12 85 10 [1,8,0,7,0,0,4,6,0,2,3] [] [] t57120 = true := by
  dsimp only [t57120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93858_ok]
  decide +kernel
def t57119 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t57119_ok : checkTreeNode 12 85 10 [1,0,7,0,0,8,4,6,9,2,3] [] [] t57119 = true := by
  decide +kernel
def t57118 : CertTree := (.dual 9998 [(769,p 0x5cb4a05a4e2d261292911c83162882),(1923,p 0xa1082)] [])
theorem t57118_ok : checkTreeNode 12 85 10 [1,0,7,0,9,8,4,6,0,2,3] [] [] t57118 = true := by
  decide +kernel
def t57117 : CertTree := (.dual 9998 [(571,p 0x5cb4a05a4e2d262241481ca3162882),(286,p 0x5cb4a05a4e292622394818a3122082),(1857,p 0xa1082)] [])
theorem t57117_ok : checkTreeNode 12 85 10 [1,0,7,9,0,8,4,6,0,2,3] [] [] t57117 = true := by
  decide +kernel
def t57116 : CertTree := (.conflictDup 0 2 6 8)
theorem t57116_ok : checkTreeNode 12 85 10 [1,9,7,0,0,8,4,6,0,2,3] [] [] t57116 = true := by
  decide +kernel
def t57115 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t57115_ok : checkTreeNode 12 85 10 [1,0,7,0,0,8,4,6,0,2,3] [9] [] t57115 = true := by
  decide +kernel
def t57114 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57114_ok : checkTreeNode 12 85 10 [1,0,7,0,8,0,4,6,9,2,3] [] [] t57114 = true := by
  decide +kernel
def t57113 : CertTree := (.advance 6 8 t93857)
theorem t57113_ok : checkTreeNode 12 85 10 [1,0,7,0,8,9,4,6,0,2,3] [] [] t57113 = true := by
  dsimp only [t57113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93857_ok]
  decide +kernel
def t57112 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57112_ok : checkTreeNode 12 85 10 [1,0,7,9,8,0,4,6,0,2,3] [] [] t57112 = true := by
  decide +kernel
def t57111 : CertTree := (.conflictDup 0 2 6 8)
theorem t57111_ok : checkTreeNode 12 85 10 [1,9,7,0,8,0,4,6,0,2,3] [] [] t57111 = true := by
  decide +kernel
def t57110 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57110_ok : checkTreeNode 12 85 10 [1,0,7,0,8,0,4,6,0,2,3] [9] [] t57110 = true := by
  decide +kernel
def t57109 : CertTree := (.conflictDup 2 4 7 9)
theorem t57109_ok : checkTreeNode 12 85 10 [1,0,7,8,0,0,4,6,9,2,3] [] [] t57109 = true := by
  decide +kernel
def t57108 : CertTree := (.advance 6 8 t93856)
theorem t57108_ok : checkTreeNode 12 85 10 [1,0,7,8,0,9,4,6,0,2,3] [] [] t57108 = true := by
  dsimp only [t57108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93856_ok]
  decide +kernel
def t57107 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57107_ok : checkTreeNode 12 85 10 [1,0,7,8,9,0,4,6,0,2,3] [] [] t57107 = true := by
  decide +kernel
def t57106 : CertTree := (.conflictDup 0 2 6 8)
theorem t57106_ok : checkTreeNode 12 85 10 [1,9,7,8,0,0,4,6,0,2,3] [] [] t57106 = true := by
  decide +kernel
def t57105 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t57105_ok : checkTreeNode 12 85 10 [1,0,7,8,0,0,4,6,0,2,3] [9] [] t57105 = true := by
  decide +kernel
def t57104 : CertTree := (.advance 6 8 t93855)
theorem t57104_ok : checkTreeNode 12 85 10 [1,8,7,0,0,0,4,6,0,2,3] [] [] t57104 = true := by
  dsimp only [t57104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93855_ok]
  decide +kernel
def t57103 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t57103_ok : checkTreeNode 12 85 10 [1,7,0,0,0,0,4,6,9,2,3] [] [] t57103 = true := by
  decide +kernel
def t57102 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c44f2c418820c2),(3,p 0x59218c6)] [])
theorem t57102_ok : checkTreeNode 12 85 10 [1,7,0,0,0,9,4,6,0,2,3] [] [] t57102 = true := by
  decide +kernel
def t57101 : CertTree := (.advance 6 8 t93854)
theorem t57101_ok : checkTreeNode 12 85 10 [1,7,0,0,9,0,4,6,0,2,3] [] [] t57101 = true := by
  dsimp only [t57101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93854_ok]
  decide +kernel
def t57100 : CertTree := (.advance 6 8 t93853)
theorem t57100_ok : checkTreeNode 12 85 10 [1,7,0,9,0,0,4,6,0,2,3] [] [] t57100 = true := by
  dsimp only [t57100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93853_ok]
  decide +kernel
def t57099 : CertTree := (.advance 6 8 t93852)
theorem t57099_ok : checkTreeNode 12 85 10 [1,7,9,0,0,0,4,6,0,2,3] [] [] t57099 = true := by
  dsimp only [t57099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93852_ok]
  decide +kernel
def t57098 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t57098_ok : checkTreeNode 12 85 10 [1,7,0,0,0,0,4,6,0,2,3] [9] [] t57098 = true := by
  decide +kernel
def t30509 : CertTree := (.conflictDup 6 8 8 10)
theorem t30509_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,4,6,8,2,3] [] [] t30509 = true := by
  decide +kernel
def t30508 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d25227962882),(1333,p 0x1238a1082),(1000,p 0x38a1082)] [])
theorem t30508_ok : checkTreeNode 12 85 9 [1,0,0,0,7,8,4,6,0,2,3] [] [] t30508 = true := by
  decide +kernel
def t30507 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30507_ok : checkTreeNode 12 85 9 [1,0,0,8,7,0,4,6,0,2,3] [] [] t30507 = true := by
  decide +kernel
def t30506 : CertTree := (.branch false t57127 [(1,t57128),(3,t57129),(5,t57130),(8,t57131)])
theorem t30506_ok : checkTreeNode 12 85 9 [1,0,8,0,7,0,4,6,0,2,3] [] [] t30506 = true := by
  dsimp only [t30506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57127_ok,t57128_ok,t57129_ok,t57130_ok,t57131_ok]
  decide +kernel
def t30505 : CertTree := (.advance 0 2 t57126)
theorem t30505_ok : checkTreeNode 12 85 9 [1,8,0,0,7,0,4,6,0,2,3] [] [] t30505 = true := by
  dsimp only [t30505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57126_ok]
  decide +kernel
def t30504 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t30504_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,4,6,0,2,3] [8] [] t30504 = true := by
  decide +kernel
def t30503 : CertTree := (.conflictDup 6 8 8 10)
theorem t30503_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,4,6,8,2,3] [] [] t30503 = true := by
  decide +kernel
def t30502 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t30502_ok : checkTreeNode 12 85 9 [1,0,0,7,0,8,4,6,0,2,3] [] [] t30502 = true := by
  decide +kernel
def t30501 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30501_ok : checkTreeNode 12 85 9 [1,0,0,7,8,0,4,6,0,2,3] [] [] t30501 = true := by
  decide +kernel
def t30500 : CertTree := (.branch false t57121 [(1,t57122),(4,t57123),(5,t57124),(8,t57125)])
theorem t30500_ok : checkTreeNode 12 85 9 [1,0,8,7,0,0,4,6,0,2,3] [] [] t30500 = true := by
  dsimp only [t30500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57121_ok,t57122_ok,t57123_ok,t57124_ok,t57125_ok]
  decide +kernel
def t30499 : CertTree := (.advance 0 2 t57120)
theorem t30499_ok : checkTreeNode 12 85 9 [1,8,0,7,0,0,4,6,0,2,3] [] [] t30499 = true := by
  dsimp only [t30499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57120_ok]
  decide +kernel
def t30498 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t30498_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,4,6,0,2,3] [8] [] t30498 = true := by
  decide +kernel
def t30497 : CertTree := (.conflictDup 6 8 8 10)
theorem t30497_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,4,6,8,2,3] [] [] t30497 = true := by
  decide +kernel
def t30496 : CertTree := (.branch false t57115 [(1,t57116),(3,t57117),(4,t57118),(8,t57119)])
theorem t30496_ok : checkTreeNode 12 85 9 [1,0,7,0,0,8,4,6,0,2,3] [] [] t30496 = true := by
  dsimp only [t30496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57115_ok,t57116_ok,t57117_ok,t57118_ok,t57119_ok]
  decide +kernel
def t30495 : CertTree := (.branch false t57110 [(1,t57111),(3,t57112),(5,t57113),(8,t57114)])
theorem t30495_ok : checkTreeNode 12 85 9 [1,0,7,0,8,0,4,6,0,2,3] [] [] t30495 = true := by
  dsimp only [t30495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57110_ok,t57111_ok,t57112_ok,t57113_ok,t57114_ok]
  decide +kernel
def t30494 : CertTree := (.branch false t57105 [(1,t57106),(4,t57107),(5,t57108),(8,t57109)])
theorem t30494_ok : checkTreeNode 12 85 9 [1,0,7,8,0,0,4,6,0,2,3] [] [] t30494 = true := by
  dsimp only [t30494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57105_ok,t57106_ok,t57107_ok,t57108_ok,t57109_ok]
  decide +kernel
def t30493 : CertTree := (.advance 0 2 t57104)
theorem t30493_ok : checkTreeNode 12 85 9 [1,8,7,0,0,0,4,6,0,2,3] [] [] t30493 = true := by
  dsimp only [t30493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57104_ok]
  decide +kernel
def t30492 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t30492_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,4,6,0,2,3] [8] [] t30492 = true := by
  decide +kernel
def t30491 : CertTree := (.branch false t57098 [(2,t57099),(3,t57100),(4,t57101),(5,t57102),(8,t57103)])
theorem t30491_ok : checkTreeNode 12 85 9 [1,7,0,0,0,0,4,6,0,2,3] [] [] t30491 = true := by
  dsimp only [t30491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57098_ok,t57099_ok,t57100_ok,t57101_ok,t57102_ok,t57103_ok]
  decide +kernel
def t15370 : CertTree := (.dual 48 [(2,p 0x2689e6962882),(1,p 0x2279a5922082),(2,p 0x2279a4922082),(3,p 0x1e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t15370_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,4,6,7,2,3] [] [] t15370 = true := by
  decide +kernel
def t15369 : CertTree := (.dual 10000 [(455,p 0x172d2816938a49889e6922082),(454,p 0x172d2816938a49889e5922082),(2273,p 0x59238a1082)] [])
theorem t15369_ok : checkTreeNode 12 85 8 [1,0,0,0,0,7,4,6,0,2,3] [] [] t15369 = true := by
  decide +kernel
def t15368 : CertTree := (.branch false t30504 [(1,t30505),(2,t30506),(3,t30507),(5,t30508),(8,t30509)])
theorem t15368_ok : checkTreeNode 12 85 8 [1,0,0,0,7,0,4,6,0,2,3] [] [] t15368 = true := by
  dsimp only [t15368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30504_ok,t30505_ok,t30506_ok,t30507_ok,t30508_ok,t30509_ok]
  decide +kernel
def t15367 : CertTree := (.branch false t30498 [(1,t30499),(2,t30500),(4,t30501),(5,t30502),(8,t30503)])
theorem t15367_ok : checkTreeNode 12 85 8 [1,0,0,7,0,0,4,6,0,2,3] [] [] t15367 = true := by
  dsimp only [t15367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30498_ok,t30499_ok,t30500_ok,t30501_ok,t30502_ok,t30503_ok]
  decide +kernel
def t15366 : CertTree := (.branch false t30492 [(1,t30493),(3,t30494),(4,t30495),(5,t30496),(8,t30497)])
theorem t15366_ok : checkTreeNode 12 85 8 [1,0,7,0,0,0,4,6,0,2,3] [] [] t15366 = true := by
  dsimp only [t15366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30492_ok,t30493_ok,t30494_ok,t30495_ok,t30496_ok,t30497_ok]
  decide +kernel
def t15365 : CertTree := (.advance 0 2 t30491)
theorem t15365_ok : checkTreeNode 12 85 8 [1,7,0,0,0,0,4,6,0,2,3] [] [] t15365 = true := by
  dsimp only [t15365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30491_ok]
  decide +kernel
def t15364 : CertTree := (.dual 48 [(2,p 0x2e5a502d272689e6962882),(1,p 0x2e5a5025272279a5922082),(2,p 0x172d282279a4922082),(3,p 0x2d291e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t15364_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,4,6,0,2,3] [7] [] t15364 = true := by
  decide +kernel
def t7183 : CertTree := (.branch false t15364 [(1,t15365),(2,t15366),(3,t15367),(4,t15368),(5,t15369),(8,t15370)])
theorem t7183_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,4,6,0,2,3] [] [] t7183 = true := by
  dsimp only [t7183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15364_ok,t15365_ok,t15366_ok,t15367_ok,t15368_ok,t15369_ok,t15370_ok]
  decide +kernel
end Pure12L85
