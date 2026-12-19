import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188776 : CertTree := (.conflictDup 4 7 8 11)
theorem t188776_ok : checkTreeNode 12 85 14 [1,9,12,0,4,2,13,7,11,5,3] [] [] t188776 = true := by
  decide +kernel
def t188775 : CertTree := (.conflictDup 3 6 8 11)
theorem t188775_ok : checkTreeNode 12 85 14 [1,9,12,13,4,2,0,7,11,5,3] [] [] t188775 = true := by
  decide +kernel
def t188774 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188774_ok : checkTreeNode 12 85 14 [1,9,12,0,4,2,0,7,11,5,3] [13] [] t188774 = true := by
  decide +kernel
def t188773 : CertTree := (.conflictDup 1 3 8 11)
theorem t188773_ok : checkTreeNode 12 85 14 [1,9,12,11,4,2,0,7,13,5,3] [] [] t188773 = true := by
  decide +kernel
def t188772 : CertTree := (.conflictDup 0 3 5 8)
theorem t188772_ok : checkTreeNode 12 85 14 [1,9,12,11,4,2,13,7,0,5,3] [] [] t188772 = true := by
  decide +kernel
def t188771 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188771_ok : checkTreeNode 12 85 14 [1,9,12,11,4,2,0,7,0,5,3] [13] [] t188771 = true := by
  decide +kernel
def t188770 : CertTree := (.conflictDup 0 3 8 11)
theorem t188770_ok : checkTreeNode 12 85 14 [1,9,11,12,4,2,0,7,13,5,3] [] [] t188770 = true := by
  decide +kernel
def t188769 : CertTree := (.conflictDup 1 3 6 8)
theorem t188769_ok : checkTreeNode 12 85 14 [1,9,11,12,4,2,13,7,0,5,3] [] [] t188769 = true := by
  decide +kernel
def t188768 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188768_ok : checkTreeNode 12 85 14 [1,9,11,12,4,2,0,7,0,5,3] [13] [] t188768 = true := by
  decide +kernel
def t188767 : CertTree := (.conflictDup 4 7 8 10)
theorem t188767_ok : checkTreeNode 12 85 14 [1,9,7,0,4,2,12,11,13,5,3] [] [] t188767 = true := by
  decide +kernel
def t188766 : CertTree := (.conflictDup 1 4 4 8)
theorem t188766_ok : checkTreeNode 12 85 14 [1,9,7,13,4,2,12,11,0,5,3] [] [] t188766 = true := by
  decide +kernel
def t188765 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188765_ok : checkTreeNode 12 85 14 [1,9,7,0,4,2,12,11,0,5,3] [13] [] t188765 = true := by
  decide +kernel
def t162002 : CertTree := (.conflictDup 6 8 8 11)
theorem t162002_ok : checkTreeNode 12 85 13 [1,9,0,0,4,2,12,7,11,5,3] [] [] t162002 = true := by
  decide +kernel
def t162001 : CertTree := (.conflictDup 3 5 8 10)
theorem t162001_ok : checkTreeNode 12 85 13 [1,9,0,12,4,2,0,7,11,5,3] [] [] t162001 = true := by
  decide +kernel
def t162000 : CertTree := (.branch false t188774 [(3,t188775),(6,t188776)])
theorem t162000_ok : checkTreeNode 12 85 13 [1,9,12,0,4,2,0,7,11,5,3] [] [] t162000 = true := by
  dsimp only [t162000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188774_ok,t188775_ok,t188776_ok]
  decide +kernel
def t161999 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161999_ok : checkTreeNode 12 85 13 [1,9,0,0,4,2,0,7,11,5,3] [12] [] t161999 = true := by
  decide +kernel
def t161998 : CertTree := (.conflictDup 3 6 8 10)
theorem t161998_ok : checkTreeNode 12 85 13 [1,9,0,11,4,2,0,7,12,5,3] [] [] t161998 = true := by
  decide +kernel
def t161997 : CertTree := (.dual 34 [(2,p 0x172d2816938a498524a34618830c2),(1,p 0x5cb4a0524e34518828c2)] [])
theorem t161997_ok : checkTreeNode 12 85 13 [1,9,0,11,4,2,12,7,0,5,3] [] [] t161997 = true := by
  decide +kernel
def t161996 : CertTree := (.branch false t188771 [(6,t188772),(8,t188773)])
theorem t161996_ok : checkTreeNode 12 85 13 [1,9,12,11,4,2,0,7,0,5,3] [] [] t161996 = true := by
  dsimp only [t161996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188771_ok,t188772_ok,t188773_ok]
  decide +kernel
def t161995 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161995_ok : checkTreeNode 12 85 13 [1,9,0,11,4,2,0,7,0,5,3] [12] [] t161995 = true := by
  decide +kernel
def t161994 : CertTree := (.conflictDup 1 3 8 11)
theorem t161994_ok : checkTreeNode 12 85 13 [1,9,11,0,4,2,0,7,12,5,3] [] [] t161994 = true := by
  decide +kernel
def t161993 : CertTree := (.conflictDup 0 3 5 8)
theorem t161993_ok : checkTreeNode 12 85 13 [1,9,11,0,4,2,12,7,0,5,3] [] [] t161993 = true := by
  decide +kernel
def t161992 : CertTree := (.branch false t188768 [(6,t188769),(8,t188770)])
theorem t161992_ok : checkTreeNode 12 85 13 [1,9,11,12,4,2,0,7,0,5,3] [] [] t161992 = true := by
  dsimp only [t161992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188768_ok,t188769_ok,t188770_ok]
  decide +kernel
def t161991 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161991_ok : checkTreeNode 12 85 13 [1,9,11,0,4,2,0,7,0,5,3] [12] [] t161991 = true := by
  decide +kernel
def t161990 : CertTree := (.conflictDup 1 3 8 10)
theorem t161990_ok : checkTreeNode 12 85 13 [1,10,7,0,4,2,0,9,12,5,3] [] [] t161990 = true := by
  decide +kernel
def t161989 : CertTree := (.conflictDup 0 3 4 7)
theorem t161989_ok : checkTreeNode 12 85 13 [1,10,7,0,4,2,12,9,0,5,3] [] [] t161989 = true := by
  decide +kernel
def t161988 : CertTree := (.conflictDup 0 3 3 6)
theorem t161988_ok : checkTreeNode 12 85 13 [1,10,7,12,4,2,0,9,0,5,3] [] [] t161988 = true := by
  decide +kernel
def t161987 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161987_ok : checkTreeNode 12 85 13 [1,10,7,0,4,2,0,9,0,5,3] [12] [] t161987 = true := by
  decide +kernel
def t161986 : CertTree := (.conflictDup 0 3 8 10)
theorem t161986_ok : checkTreeNode 12 85 13 [1,9,7,0,4,2,0,11,12,5,3] [] [] t161986 = true := by
  decide +kernel
def t161985 : CertTree := (.branch false t188765 [(3,t188766),(8,t188767)])
theorem t161985_ok : checkTreeNode 12 85 13 [1,9,7,0,4,2,12,11,0,5,3] [] [] t161985 = true := by
  dsimp only [t161985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188765_ok,t188766_ok,t188767_ok]
  decide +kernel
def t161984 : CertTree := (.conflictDup 1 3 3 5)
theorem t161984_ok : checkTreeNode 12 85 13 [1,9,7,12,4,2,0,11,0,5,3] [] [] t161984 = true := by
  decide +kernel
def t161983 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161983_ok : checkTreeNode 12 85 13 [1,9,7,0,4,2,0,11,0,5,3] [12] [] t161983 = true := by
  decide +kernel
def t123961 : CertTree := (.branch false t161999 [(2,t162000),(3,t162001),(6,t162002)])
theorem t123961_ok : checkTreeNode 12 85 12 [1,9,0,0,4,2,0,7,11,5,3] [] [] t123961 = true := by
  dsimp only [t123961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161999_ok,t162000_ok,t162001_ok,t162002_ok]
  decide +kernel
def t123960 : CertTree := (.dual 15 [(1,p 0x5cb4a05a4e2d261692913c618830c2)] [])
theorem t123960_ok : checkTreeNode 12 85 12 [1,9,0,0,4,2,11,7,0,5,3] [] [] t123960 = true := by
  decide +kernel
def t123959 : CertTree := (.branch false t161995 [(2,t161996),(6,t161997),(8,t161998)])
theorem t123959_ok : checkTreeNode 12 85 12 [1,9,0,11,4,2,0,7,0,5,3] [] [] t123959 = true := by
  dsimp only [t123959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161995_ok,t161996_ok,t161997_ok,t161998_ok]
  decide +kernel
def t123958 : CertTree := (.branch false t161991 [(3,t161992),(6,t161993),(8,t161994)])
theorem t123958_ok : checkTreeNode 12 85 12 [1,9,11,0,4,2,0,7,0,5,3] [] [] t123958 = true := by
  dsimp only [t123958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161991_ok,t161992_ok,t161993_ok,t161994_ok]
  decide +kernel
def t123957 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123957_ok : checkTreeNode 12 85 12 [1,9,0,0,4,2,0,7,0,5,3] [11] [] t123957 = true := by
  decide +kernel
def t123956 : CertTree := (.branch false t161987 [(3,t161988),(6,t161989),(8,t161990)])
theorem t123956_ok : checkTreeNode 12 85 12 [1,10,7,0,4,2,0,9,0,5,3] [] [] t123956 = true := by
  dsimp only [t123956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161987_ok,t161988_ok,t161989_ok,t161990_ok]
  decide +kernel
def t123955 : CertTree := (.conflictDup 1 3 8 10)
theorem t123955_ok : checkTreeNode 12 85 12 [1,9,7,0,4,2,0,0,11,5,3] [] [] t123955 = true := by
  decide +kernel
def t123954 : CertTree := (.branch false t161983 [(3,t161984),(6,t161985),(8,t161986)])
theorem t123954_ok : checkTreeNode 12 85 12 [1,9,7,0,4,2,0,11,0,5,3] [] [] t123954 = true := by
  dsimp only [t123954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161983_ok,t161984_ok,t161985_ok,t161986_ok]
  decide +kernel
def t123953 : CertTree := (.conflictDup 0 3 4 7)
theorem t123953_ok : checkTreeNode 12 85 12 [1,9,7,0,4,2,11,0,0,5,3] [] [] t123953 = true := by
  decide +kernel
def t123952 : CertTree := (.conflictDup 0 3 3 6)
theorem t123952_ok : checkTreeNode 12 85 12 [1,9,7,11,4,2,0,0,0,5,3] [] [] t123952 = true := by
  decide +kernel
def t123951 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t123951_ok : checkTreeNode 12 85 12 [1,9,7,0,4,2,0,0,0,5,3] [11] [] t123951 = true := by
  decide +kernel
def t123950 : CertTree := (.conflictDup 5 7 9 11)
theorem t123950_ok : checkTreeNode 12 85 12 [1,7,0,0,4,2,11,9,5,10,3] [] [] t123950 = true := by
  decide +kernel
def t123949 : CertTree := (.conflictDup 3 5 8 10)
theorem t123949_ok : checkTreeNode 12 85 12 [1,7,0,11,4,2,0,9,5,10,3] [] [] t123949 = true := by
  decide +kernel
def t123948 : CertTree := (.conflictDup 1 3 8 11)
theorem t123948_ok : checkTreeNode 12 85 12 [1,7,11,0,4,2,0,9,5,10,3] [] [] t123948 = true := by
  decide +kernel
def t123947 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123947_ok : checkTreeNode 12 85 12 [1,7,0,0,4,2,0,9,5,10,3] [11] [] t123947 = true := by
  decide +kernel
def t86921 : CertTree := (.branch false t123957 [(2,t123958),(3,t123959),(6,t123960),(8,t123961)])
theorem t86921_ok : checkTreeNode 12 85 11 [1,9,0,0,4,2,0,7,0,5,3] [] [] t86921 = true := by
  dsimp only [t86921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123957_ok,t123958_ok,t123959_ok,t123960_ok,t123961_ok]
  decide +kernel
def t86920 : CertTree := (.dual 6 [(1,p 0x1120e610728d18830e1882)] [])
theorem t86920_ok : checkTreeNode 12 85 11 [1,0,7,0,4,2,0,10,9,5,3] [] [] t86920 = true := by
  decide +kernel
def t86919 : CertTree := (.dual 10006 [(417,p 0x2e5a0e2d0616829120831e3882),(2500,p 0x421010840a1082)] [])
theorem t86919_ok : checkTreeNode 12 85 11 [1,0,7,0,4,2,10,0,9,5,3] [] [] t86919 = true := by
  decide +kernel
def t86918 : CertTree := (.conflictDup 2 4 8 11)
theorem t86918_ok : checkTreeNode 12 85 11 [1,0,7,10,4,2,0,0,9,5,3] [] [] t86918 = true := by
  decide +kernel
def t86917 : CertTree := (.conflictDup 1 3 8 11)
theorem t86917_ok : checkTreeNode 12 85 11 [1,10,7,0,4,2,0,0,9,5,3] [] [] t86917 = true := by
  decide +kernel
def t86916 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t86916_ok : checkTreeNode 12 85 11 [1,0,7,0,4,2,0,0,9,5,3] [10] [] t86916 = true := by
  decide +kernel
def t86915 : CertTree := (.dual 6 [(1,p 0x1120e610728d18830e1882)] [])
theorem t86915_ok : checkTreeNode 12 85 11 [1,0,7,0,4,2,0,9,10,5,3] [] [] t86915 = true := by
  decide +kernel
def t86914 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb96940d14830e1882)] [])
theorem t86914_ok : checkTreeNode 12 85 11 [1,0,7,0,4,2,10,9,0,5,3] [] [] t86914 = true := by
  decide +kernel
def t86913 : CertTree := (.dual 33 [(1,p 0x5cb4a0b96730b39441c81ce31a3082),(3,p 0x172d282241cc1ce50e1882)] [])
theorem t86913_ok : checkTreeNode 12 85 11 [1,0,7,10,4,2,0,9,0,5,3] [] [] t86913 = true := by
  decide +kernel
def t86912 : CertTree := (.advance 0 2 t123956)
theorem t86912_ok : checkTreeNode 12 85 11 [1,10,7,0,4,2,0,9,0,5,3] [] [] t86912 = true := by
  dsimp only [t86912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123956_ok]
  decide +kernel
def t86911 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t86911_ok : checkTreeNode 12 85 11 [1,0,7,0,4,2,0,9,0,5,3] [10] [] t86911 = true := by
  decide +kernel
def t86910 : CertTree := (.branch false t123951 [(3,t123952),(6,t123953),(7,t123954),(8,t123955)])
theorem t86910_ok : checkTreeNode 12 85 11 [1,9,7,0,4,2,0,0,0,5,3] [] [] t86910 = true := by
  dsimp only [t86910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123951_ok,t123952_ok,t123953_ok,t123954_ok,t123955_ok]
  decide +kernel
def t86909 : CertTree := (.branch false t123947 [(2,t123948),(3,t123949),(6,t123950)])
theorem t86909_ok : checkTreeNode 12 85 11 [1,7,0,0,4,2,0,9,5,10,3] [] [] t86909 = true := by
  dsimp only [t86909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123947_ok,t123948_ok,t123949_ok,t123950_ok]
  decide +kernel
def t86908 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t86908_ok : checkTreeNode 12 85 11 [1,7,0,0,4,2,10,9,5,0,3] [] [] t86908 = true := by
  decide +kernel
def t86907 : CertTree := (.conflictDup 3 5 7 9)
theorem t86907_ok : checkTreeNode 12 85 11 [1,7,0,10,4,2,0,9,5,0,3] [] [] t86907 = true := by
  decide +kernel
def t86906 : CertTree := (.dual 13 [(1,p 0xb96a48b520b94730939478c41862083102)] [])
theorem t86906_ok : checkTreeNode 12 85 11 [1,7,10,0,4,2,0,9,5,0,3] [] [] t86906 = true := by
  decide +kernel
def t86905 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t86905_ok : checkTreeNode 12 85 11 [1,7,0,0,4,2,0,9,5,0,3] [10] [] t86905 = true := by
  decide +kernel
def t86904 : CertTree := (.dual 3 [(1,p 0x2678e73073943108)] [])
theorem t86904_ok : checkTreeNode 12 85 11 [1,7,9,0,4,2,0,0,5,10,3] [] [] t86904 = true := by
  decide +kernel
def t86903 : CertTree := (.dual 13 [(1,p 0xb96a48b520b94730939478c41862083102)] [])
theorem t86903_ok : checkTreeNode 12 85 11 [1,7,9,0,4,2,0,10,5,0,3] [] [] t86903 = true := by
  decide +kernel
def t86902 : CertTree := (.conflictDup 1 3 4 7)
theorem t86902_ok : checkTreeNode 12 85 11 [1,7,9,0,4,2,10,0,5,0,3] [] [] t86902 = true := by
  decide +kernel
def t86901 : CertTree := (.conflictDup 1 3 3 6)
theorem t86901_ok : checkTreeNode 12 85 11 [1,7,9,10,4,2,0,0,5,0,3] [] [] t86901 = true := by
  decide +kernel
def t86900 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t86900_ok : checkTreeNode 12 85 11 [1,7,9,0,4,2,0,0,5,0,3] [10] [] t86900 = true := by
  decide +kernel
def t50984 : CertTree := (.dual 10002 [(1667,p 0x2241cc20e51a58e1882),(833,p 0x1638a1082),(833,p 0x38a1082)] [])
theorem t50984_ok : checkTreeNode 12 85 10 [1,0,0,0,4,2,0,7,9,5,3] [] [] t50984 = true := by
  decide +kernel
def t50983 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082)] [])
theorem t50983_ok : checkTreeNode 12 85 10 [1,0,0,0,4,2,9,7,0,5,3] [] [] t50983 = true := by
  decide +kernel
def t50982 : CertTree := (.dual 10000 [(227,p 0xb9694172ce614728839069a3082),(682,p 0x5cb4a089073083946922082),(455,p 0x5cb4a0890730739448e1882)] [])
theorem t50982_ok : checkTreeNode 12 85 10 [1,0,0,9,4,2,0,7,0,5,3] [] [] t50982 = true := by
  decide +kernel
def t50981 : CertTree := (.dual 6 [(1,p 0xb96941120e610728d18830e1882)] [])
theorem t50981_ok : checkTreeNode 12 85 10 [1,0,9,0,4,2,0,7,0,5,3] [] [] t50981 = true := by
  decide +kernel
def t50980 : CertTree := (.advance 0 2 t86921)
theorem t50980_ok : checkTreeNode 12 85 10 [1,9,0,0,4,2,0,7,0,5,3] [] [] t50980 = true := by
  dsimp only [t50980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86921_ok]
  decide +kernel
def t50979 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t50979_ok : checkTreeNode 12 85 10 [1,0,0,0,4,2,0,7,0,5,3] [9] [] t50979 = true := by
  decide +kernel
def t50978 : CertTree := (.branch false t86916 [(1,t86917),(3,t86918),(6,t86919),(7,t86920)])
theorem t50978_ok : checkTreeNode 12 85 10 [1,0,7,0,4,2,0,0,9,5,3] [] [] t50978 = true := by
  dsimp only [t50978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86916_ok,t86917_ok,t86918_ok,t86919_ok,t86920_ok]
  decide +kernel
def t50977 : CertTree := (.branch false t86911 [(1,t86912),(3,t86913),(6,t86914),(8,t86915)])
theorem t50977_ok : checkTreeNode 12 85 10 [1,0,7,0,4,2,0,9,0,5,3] [] [] t50977 = true := by
  dsimp only [t50977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86911_ok,t86912_ok,t86913_ok,t86914_ok,t86915_ok]
  decide +kernel
def t50976 : CertTree := (.dual 20 [(1,p 0xbae5a0e2d0616829120831e3882),(2,p 0x2a421010840e1882)] [])
theorem t50976_ok : checkTreeNode 12 85 10 [1,0,7,0,4,2,9,0,0,5,3] [] [] t50976 = true := by
  decide +kernel
def t50975 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t50975_ok : checkTreeNode 12 85 10 [1,0,7,9,4,2,0,0,0,5,3] [] [] t50975 = true := by
  decide +kernel
def t50974 : CertTree := (.advance 0 2 t86910)
theorem t50974_ok : checkTreeNode 12 85 10 [1,9,7,0,4,2,0,0,0,5,3] [] [] t50974 = true := by
  dsimp only [t50974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86910_ok]
  decide +kernel
def t50973 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t50973_ok : checkTreeNode 12 85 10 [1,0,7,0,4,2,0,0,0,5,3] [9] [] t50973 = true := by
  decide +kernel
def t50972 : CertTree := (.dual 3 [(1,p 0x4cf1ce60e728d1c318818c2)] [])
theorem t50972_ok : checkTreeNode 12 85 10 [1,7,0,0,4,2,0,0,5,9,3] [] [] t50972 = true := by
  decide +kernel
def t50971 : CertTree := (.branch false t86905 [(2,t86906),(3,t86907),(6,t86908),(9,t86909)])
theorem t50971_ok : checkTreeNode 12 85 10 [1,7,0,0,4,2,0,9,5,0,3] [] [] t50971 = true := by
  dsimp only [t50971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86905_ok,t86906_ok,t86907_ok,t86908_ok,t86909_ok]
  decide +kernel
def t50970 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e29061482913c618830c2),(294,p 0x172d492e520e250612828f34618830c2),(294,p 0x5cb524990838d1c318818c2),(294,p 0x172d4912840d1c318818c2),(883,p 0x16a50842018c6),(882,p 0x5294)] [])
theorem t50970_ok : checkTreeNode 12 85 10 [1,7,0,0,4,2,9,0,5,0,3] [] [] t50970 = true := by
  decide +kernel
def t50969 : CertTree := (.dual 9998 [(294,p 0x172d492eb94730a39441c83c618830c2),(294,p 0x172d492ea92730939439c834618830c2),(294,p 0xb96a49344739839ca1c318818c2),(294,p 0xb96a4933c739839ca1c318818c2),(883,p 0x16a50842018c6),(882,p 0x5294)] [])
theorem t50969_ok : checkTreeNode 12 85 10 [1,7,0,9,4,2,0,0,5,0,3] [] [] t50969 = true := by
  decide +kernel
def t50968 : CertTree := (.branch false t86900 [(3,t86901),(6,t86902),(7,t86903),(9,t86904)])
theorem t50968_ok : checkTreeNode 12 85 10 [1,7,9,0,4,2,0,0,5,0,3] [] [] t50968 = true := by
  dsimp only [t50968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86900_ok,t86901_ok,t86902_ok,t86903_ok,t86904_ok]
  decide +kernel
def t50967 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t50967_ok : checkTreeNode 12 85 10 [1,7,0,0,4,2,0,0,5,0,3] [9] [] t50967 = true := by
  decide +kernel
def t50966 : CertTree := (.dual 10005 [(385,p 0x172ce614728f1c831a3082),(769,p 0x1120e60e728d18830e1882),(1538,p 0xa1082)] [])
theorem t50966_ok : checkTreeNode 12 85 10 [1,0,5,0,4,2,0,9,8,7,3] [] [] t50966 = true := by
  decide +kernel
def t50965 : CertTree := (.conflictDup 4 7 8 10)
theorem t50965_ok : checkTreeNode 12 85 10 [1,0,5,0,4,2,9,0,8,7,3] [] [] t50965 = true := by
  decide +kernel
def t50964 : CertTree := (.conflictDup 2 5 8 11)
theorem t50964_ok : checkTreeNode 12 85 10 [1,0,5,9,4,2,0,0,8,7,3] [] [] t50964 = true := by
  decide +kernel
def t50963 : CertTree := (.conflictDup 0 2 9 11)
theorem t50963_ok : checkTreeNode 12 85 10 [1,9,5,0,4,2,0,0,8,7,3] [] [] t50963 = true := by
  decide +kernel
def t50962 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t50962_ok : checkTreeNode 12 85 10 [1,0,5,0,4,2,0,0,8,7,3] [9] [] t50962 = true := by
  decide +kernel
def t50961 : CertTree := (.dual 10005 [(385,p 0x172ce614728f1c831a3082),(769,p 0x1120e60e728d18830e1882),(1538,p 0xa1082)] [])
theorem t50961_ok : checkTreeNode 12 85 10 [1,0,5,0,4,2,0,8,9,7,3] [] [] t50961 = true := by
  decide +kernel
def t50960 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d2616929120831e3882),(2,p 0x525210840e1882)] [])
theorem t50960_ok : checkTreeNode 12 85 10 [1,0,5,0,4,2,9,8,0,7,3] [] [] t50960 = true := by
  decide +kernel
def t50959 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t50959_ok : checkTreeNode 12 85 10 [1,0,5,9,4,2,0,8,0,7,3] [] [] t50959 = true := by
  decide +kernel
def t50958 : CertTree := (.conflictDup 0 2 9 11)
theorem t50958_ok : checkTreeNode 12 85 10 [1,9,5,0,4,2,0,8,0,7,3] [] [] t50958 = true := by
  decide +kernel
def t50957 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t50957_ok : checkTreeNode 12 85 10 [1,0,5,0,4,2,0,8,0,7,3] [9] [] t50957 = true := by
  decide +kernel
def t50956 : CertTree := (.dual 10005 [(385,p 0x172ce614728f1c831a3082),(769,p 0x1120e60e728d18830e1882),(1538,p 0xa1082)] [])
theorem t50956_ok : checkTreeNode 12 85 10 [1,0,5,0,4,2,0,9,7,8,3] [] [] t50956 = true := by
  decide +kernel
def t50955 : CertTree := (.conflictDup 5 7 9 11)
theorem t50955_ok : checkTreeNode 12 85 10 [1,0,5,0,4,2,9,0,7,8,3] [] [] t50955 = true := by
  decide +kernel
def t50954 : CertTree := (.conflictDup 2 5 8 11)
theorem t50954_ok : checkTreeNode 12 85 10 [1,0,5,9,4,2,0,0,7,8,3] [] [] t50954 = true := by
  decide +kernel
def t50953 : CertTree := (.conflictDup 0 3 8 10)
theorem t50953_ok : checkTreeNode 12 85 10 [1,9,5,0,4,2,0,0,7,8,3] [] [] t50953 = true := by
  decide +kernel
def t50952 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t50952_ok : checkTreeNode 12 85 10 [1,0,5,0,4,2,0,0,7,8,3] [9] [] t50952 = true := by
  decide +kernel
def t26657 : CertTree := (.branch false t50979 [(1,t50980),(2,t50981),(3,t50982),(6,t50983),(8,t50984)])
theorem t26657_ok : checkTreeNode 12 85 9 [1,0,0,0,4,2,0,7,0,5,3] [] [] t26657 = true := by
  dsimp only [t26657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50979_ok,t50980_ok,t50981_ok,t50982_ok,t50983_ok,t50984_ok]
  decide +kernel
def t26656 : CertTree := (.branch false t50973 [(1,t50974),(3,t50975),(6,t50976),(7,t50977),(8,t50978)])
theorem t26656_ok : checkTreeNode 12 85 9 [1,0,7,0,4,2,0,0,0,5,3] [] [] t26656 = true := by
  dsimp only [t26656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50973_ok,t50974_ok,t50975_ok,t50976_ok,t50977_ok,t50978_ok]
  decide +kernel
def t26655 : CertTree := (.dual 10002 [(273,p 0x5d72ce614728f1c831a3082),(272,p 0x5d120e60e728d10830e1882),(1182,p 0x54f1ce60e728d10830e1882),(364,p 0x99e39cc10840e1882)] [])
theorem t26655_ok : checkTreeNode 12 85 9 [1,0,7,0,4,2,0,0,5,8,3] [] [] t26655 = true := by
  decide +kernel
def t26654 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x294a0a1082)] [])
theorem t26654_ok : checkTreeNode 12 85 9 [1,0,7,0,4,2,0,8,5,0,3] [] [] t26654 = true := by
  decide +kernel
def t26653 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t26653_ok : checkTreeNode 12 85 9 [1,0,7,0,4,2,8,0,5,0,3] [] [] t26653 = true := by
  decide +kernel
def t26652 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t26652_ok : checkTreeNode 12 85 9 [1,0,7,8,4,2,0,0,5,0,3] [] [] t26652 = true := by
  decide +kernel
def t26651 : CertTree := (.dual 10000 [(588,p 0x172d492ea92730939478c41862083102),(1177,p 0x172d492678e73073942908),(1176,p 0xa5284210)] [])
theorem t26651_ok : checkTreeNode 12 85 9 [1,8,7,0,4,2,0,0,5,0,3] [] [] t26651 = true := by
  decide +kernel
def t26650 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t26650_ok : checkTreeNode 12 85 9 [1,0,7,0,4,2,0,0,5,0,3] [8] [] t26650 = true := by
  decide +kernel
def t26649 : CertTree := (.branch false t50967 [(2,t50968),(3,t50969),(6,t50970),(7,t50971),(9,t50972)])
theorem t26649_ok : checkTreeNode 12 85 9 [1,7,0,0,4,2,0,0,5,0,3] [] [] t26649 = true := by
  dsimp only [t26649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50967_ok,t50968_ok,t50969_ok,t50970_ok,t50971_ok,t50972_ok]
  decide +kernel
def t26648 : CertTree := (.branch false t50962 [(1,t50963),(3,t50964),(6,t50965),(7,t50966)])
theorem t26648_ok : checkTreeNode 12 85 9 [1,0,5,0,4,2,0,0,8,7,3] [] [] t26648 = true := by
  dsimp only [t26648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50962_ok,t50963_ok,t50964_ok,t50965_ok,t50966_ok]
  decide +kernel
def t26647 : CertTree := (.branch false t50957 [(1,t50958),(3,t50959),(6,t50960),(8,t50961)])
theorem t26647_ok : checkTreeNode 12 85 9 [1,0,5,0,4,2,0,8,0,7,3] [] [] t26647 = true := by
  dsimp only [t26647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50957_ok,t50958_ok,t50959_ok,t50960_ok,t50961_ok]
  decide +kernel
def t26646 : CertTree := (.conflictDup 5 7 9 11)
theorem t26646_ok : checkTreeNode 12 85 9 [1,0,5,0,4,2,8,0,0,7,3] [] [] t26646 = true := by
  decide +kernel
def t26645 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t26645_ok : checkTreeNode 12 85 9 [1,0,5,8,4,2,0,0,0,7,3] [] [] t26645 = true := by
  decide +kernel
def t26644 : CertTree := (.dual 10001 [(185,p 0xbae992730839478e41862083102),(556,p 0xbae990730839468c41852082902),(370,p 0x2e99e39cc1ce51a2906),(3148,p 0x9a239ce)] [])
theorem t26644_ok : checkTreeNode 12 85 9 [1,8,5,0,4,2,0,0,0,7,3] [] [] t26644 = true := by
  decide +kernel
def t26643 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t26643_ok : checkTreeNode 12 85 9 [1,0,5,0,4,2,0,0,0,7,3] [8] [] t26643 = true := by
  decide +kernel
def t26642 : CertTree := (.branch false t50952 [(1,t50953),(3,t50954),(6,t50955),(7,t50956)])
theorem t26642_ok : checkTreeNode 12 85 9 [1,0,5,0,4,2,0,0,7,8,3] [] [] t26642 = true := by
  dsimp only [t26642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50952_ok,t50953_ok,t50954_ok,t50955_ok,t50956_ok]
  decide +kernel
def t26641 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x294a0a1082)] [])
theorem t26641_ok : checkTreeNode 12 85 9 [1,0,5,0,4,2,0,8,7,0,3] [] [] t26641 = true := by
  decide +kernel
def t26640 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t26640_ok : checkTreeNode 12 85 9 [1,0,5,0,4,2,8,0,7,0,3] [] [] t26640 = true := by
  decide +kernel
def t26639 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t26639_ok : checkTreeNode 12 85 9 [1,0,5,8,4,2,0,0,7,0,3] [] [] t26639 = true := by
  decide +kernel
def t26638 : CertTree := (.dual 10000 [(588,p 0x172d492ea92730939478c41862083102),(1177,p 0x172d492678e73073942908),(1176,p 0xa5284210)] [])
theorem t26638_ok : checkTreeNode 12 85 9 [1,8,5,0,4,2,0,0,7,0,3] [] [] t26638 = true := by
  decide +kernel
def t26637 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t26637_ok : checkTreeNode 12 85 9 [1,0,5,0,4,2,0,0,7,0,3] [8] [] t26637 = true := by
  decide +kernel
def t13245 : CertTree := (.dual 9998 [(205,p 0xbae59cc2ce52279a3082),(137,p 0xba239cc1ce51a58e1882),(206,p 0xba239cc1ce51a48e1882),(753,p 0xb9e39cc1ce51a48e1882),(137,p 0x99e39cc1ce51a48e1882),(343,p 0x99e39cc1ce51a38e1882),(411,p 0x99e39cc1ce51638e1882)] [])
theorem t13245_ok : checkTreeNode 12 85 8 [1,0,0,0,4,2,0,0,7,5,3] [] [] t13245 = true := by
  decide +kernel
def t13244 : CertTree := (.advance 9 11 t26657)
theorem t13244_ok : checkTreeNode 12 85 8 [1,0,0,0,4,2,0,7,0,5,3] [] [] t13244 = true := by
  dsimp only [t13244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26657_ok]
  decide +kernel
def t13243 : CertTree := (.dual 9998 [(294,p 0x175cb41c520c29052279a3082),(294,p 0x175ca41c4a0c25051e69a3082),(294,p 0x5d321071a38e1882),(294,p 0x1725081a38e1882),(883,p 0x4c842038a1082)] [])
theorem t13243_ok : checkTreeNode 12 85 8 [1,0,0,0,4,2,7,0,0,5,3] [] [] t13243 = true := by
  decide +kernel
def t13242 : CertTree := (.dual 9998 [(294,p 0x175d728e614728839079a3082),(294,p 0x175d524e612728739069a3082),(294,p 0xba688e730739438e1882),(294,p 0xba678e730739438e1882),(883,p 0x4c842038a1082)] [])
theorem t13242_ok : checkTreeNode 12 85 8 [1,0,0,7,4,2,0,0,0,5,3] [] [] t13242 = true := by
  decide +kernel
def t13241 : CertTree := (.advance 9 11 t26656)
theorem t13241_ok : checkTreeNode 12 85 8 [1,0,7,0,4,2,0,0,0,5,3] [] [] t13241 = true := by
  dsimp only [t13241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26656_ok]
  decide +kernel
def t13240 : CertTree := (.conflictDup 0 2 9 11)
theorem t13240_ok : checkTreeNode 12 85 8 [1,7,0,0,4,2,0,0,0,5,3] [] [] t13240 = true := by
  decide +kernel
def t13239 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t13239_ok : checkTreeNode 12 85 8 [1,0,0,0,4,2,0,0,0,5,3] [7] [] t13239 = true := by
  decide +kernel
def t13238 : CertTree := (.dual 9998 [(205,p 0xbae59cc2ce52279a3082),(137,p 0xba239cc1ce51a58e1882),(206,p 0xba239cc1ce51a48e1882),(753,p 0xb9e39cc1ce51a48e1882),(137,p 0x99e39cc1ce51a48e1882),(343,p 0x99e39cc1ce51a38e1882),(411,p 0x99e39cc1ce51638e1882)] [])
theorem t13238_ok : checkTreeNode 12 85 8 [1,0,0,0,4,2,0,0,5,7,3] [] [] t13238 = true := by
  decide +kernel
def t13237 : CertTree := (.dual 9998 [(588,p 0x2e5a922d482e51cc24e51e69a3082),(588,p 0x2e5a922d482239cc1ce51a48e1882),(589,p 0xb52838a1082)] [])
theorem t13237_ok : checkTreeNode 12 85 8 [1,0,0,0,4,2,0,7,5,0,3] [] [] t13237 = true := by
  decide +kernel
def t13236 : CertTree := (.dual 9998 [(294,p 0x2e5a925cb41c520c29052279a3082),(294,p 0x2e5a925ca41c4a0c25051e69a3082),(294,p 0xb96a49321071a38e1882),(294,p 0x2e5a9225081a38e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t13236_ok : checkTreeNode 12 85 8 [1,0,0,0,4,2,7,0,5,0,3] [] [] t13236 = true := by
  decide +kernel
def t13235 : CertTree := (.dual 9998 [(294,p 0x2e5a925d728e614728839079a3082),(294,p 0x2e5a925d524e612728739069a3082),(294,p 0x172d492688e730739438e1882),(294,p 0x172d492678e730739438e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t13235_ok : checkTreeNode 12 85 8 [1,0,0,7,4,2,0,0,5,0,3] [] [] t13235 = true := by
  decide +kernel
def t13234 : CertTree := (.branch false t26650 [(1,t26651),(3,t26652),(6,t26653),(7,t26654),(9,t26655)])
theorem t13234_ok : checkTreeNode 12 85 8 [1,0,7,0,4,2,0,0,5,0,3] [] [] t13234 = true := by
  dsimp only [t13234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26650_ok,t26651_ok,t26652_ok,t26653_ok,t26654_ok,t26655_ok]
  decide +kernel
def t13233 : CertTree := (.advance 0 2 t26649)
theorem t13233_ok : checkTreeNode 12 85 8 [1,7,0,0,4,2,0,0,5,0,3] [] [] t13233 = true := by
  dsimp only [t13233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26649_ok]
  decide +kernel
def t13232 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc20e51e6962882),(1,p 0x5cb524ba641cc1ce51a5922082),(2,p 0x5cb524ba241cc1ce51a4922082),(3,p 0x2e5a924511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t13232_ok : checkTreeNode 12 85 8 [1,0,0,0,4,2,0,0,5,0,3] [7] [] t13232 = true := by
  decide +kernel
def t13231 : CertTree := (.branch false t26643 [(1,t26644),(3,t26645),(6,t26646),(7,t26647),(8,t26648)])
theorem t13231_ok : checkTreeNode 12 85 8 [1,0,5,0,4,2,0,0,0,7,3] [] [] t13231 = true := by
  dsimp only [t13231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26643_ok,t26644_ok,t26645_ok,t26646_ok,t26647_ok,t26648_ok]
  decide +kernel
def t13230 : CertTree := (.branch false t26637 [(1,t26638),(3,t26639),(6,t26640),(7,t26641),(9,t26642)])
theorem t13230_ok : checkTreeNode 12 85 8 [1,0,5,0,4,2,0,0,7,0,3] [] [] t13230 = true := by
  dsimp only [t13230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26637_ok,t26638_ok,t26639_ok,t26640_ok,t26641_ok,t26642_ok]
  decide +kernel
def t13229 : CertTree := (.dual 9998 [(357,p 0x2eb9694172ce61472911c831a3082),(357,p 0x2eb96941524e612728f18831a3082),(1429,p 0x1725290a1082)] [])
theorem t13229_ok : checkTreeNode 12 85 8 [1,0,5,0,4,2,0,7,0,0,3] [] [] t13229 = true := by
  decide +kernel
def t13228 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e29061482911c831a3082),(294,p 0x2ebae520e250612828f18831a3082),(294,p 0x2eba6420e18840e1882),(294,p 0xbae4a1018840e1882),(883,p 0x5d321080a1082),(882,p 0x5294)] [])
theorem t13228_ok : checkTreeNode 12 85 8 [1,0,5,0,4,2,7,0,0,0,3] [] [] t13228 = true := by
  decide +kernel
def t13227 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t13227_ok : checkTreeNode 12 85 8 [1,0,5,7,4,2,0,0,0,0,3] [] [] t13227 = true := by
  decide +kernel
def t13226 : CertTree := (.dual 9998 [(714,p 0x2ebae992730839478e41862083102),(2857,p 0x2e9a239ce)] [])
theorem t13226_ok : checkTreeNode 12 85 8 [1,7,5,0,4,2,0,0,0,0,3] [] [] t13226 = true := by
  decide +kernel
def t13225 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t13225_ok : checkTreeNode 12 85 8 [1,0,5,0,4,2,0,0,0,0,3] [7] [] t13225 = true := by
  decide +kernel
def t5849 : CertTree := (.branch false t13239 [(1,t13240),(2,t13241),(3,t13242),(6,t13243),(7,t13244),(8,t13245)])
theorem t5849_ok : checkTreeNode 12 85 7 [1,0,0,0,4,2,0,0,0,5,3] [] [] t5849 = true := by
  dsimp only [t5849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13239_ok,t13240_ok,t13241_ok,t13242_ok,t13243_ok,t13244_ok,t13245_ok]
  decide +kernel
def t5848 : CertTree := (.branch false t13232 [(1,t13233),(2,t13234),(3,t13235),(6,t13236),(7,t13237),(9,t13238)])
theorem t5848_ok : checkTreeNode 12 85 7 [1,0,0,0,4,2,0,0,5,0,3] [] [] t5848 = true := by
  dsimp only [t5848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13232_ok,t13233_ok,t13234_ok,t13235_ok,t13236_ok,t13237_ok,t13238_ok]
  decide +kernel
def t5847 : CertTree := (.branch false t13225 [(1,t13226),(3,t13227),(6,t13228),(7,t13229),(8,t13230),(9,t13231)])
theorem t5847_ok : checkTreeNode 12 85 7 [1,0,5,0,4,2,0,0,0,0,3] [] [] t5847 = true := by
  dsimp only [t5847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13225_ok,t13226_ok,t13227_ok,t13228_ok,t13229_ok,t13230_ok,t13231_ok]
  decide +kernel
def t2152 : CertTree := (.advance 4 6 t5849)
theorem t2152_ok : checkTreeNode 12 85 6 [1,0,0,0,4,2,0,0,0,5,3] [] [] t2152 = true := by
  dsimp only [t2152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5849_ok]
  decide +kernel
def t2151 : CertTree := (.advance 4 6 t5848)
theorem t2151_ok : checkTreeNode 12 85 6 [1,0,0,0,4,2,0,0,5,0,3] [] [] t2151 = true := by
  dsimp only [t2151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5848_ok]
  decide +kernel
def t2150 : CertTree := (.dual 9998 [(714,p 0x5d72d282e51cc24e52269a3082),(1429,p 0x5c94a438a1082),(714,p 0x5294)] [])
theorem t2150_ok : checkTreeNode 12 85 6 [1,0,0,0,4,2,0,5,0,0,3] [] [] t2150 = true := by
  decide +kernel
def t2149 : CertTree := (.dual 10003 [(365,p 0x5d75cb41c5a0c29052279a3082),(208,p 0x5d75c941c4a0c21051e69a3082),(104,p 0x2eba6420e21061a48e1882),(469,p 0x5d725081a38e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t2149_ok : checkTreeNode 12 85 6 [1,0,0,0,4,2,5,0,0,0,3] [] [] t2149 = true := by
  decide +kernel
def t2148 : CertTree := (.dual 10004 [(365,p 0x5d75d72ce614728839079a3082),(208,p 0x5d75d324e610728739069a3082),(104,p 0x2eba6890730739448e1882),(469,p 0x2eba678e730739438e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t2148_ok : checkTreeNode 12 85 6 [1,0,0,5,4,2,0,0,0,0,3] [] [] t2148 = true := by
  decide +kernel
def t2147 : CertTree := (.advance 4 6 t5847)
theorem t2147_ok : checkTreeNode 12 85 6 [1,0,5,0,4,2,0,0,0,0,3] [] [] t2147 = true := by
  dsimp only [t2147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5847_ok]
  decide +kernel
def t2146 : CertTree := (.conflictDup 0 2 4 6)
theorem t2146_ok : checkTreeNode 12 85 6 [1,5,0,0,4,2,0,0,0,0,3] [] [] t2146 = true := by
  decide +kernel
def t2145 : CertTree := (.dual 48 [(2,p 0xbaebae49cc20e51e6962882),(1,p 0xbaeba641cc1ce51a5922082),(2,p 0xbaeba241cc1ce51a4922082),(3,p 0x5d74511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t2145_ok : checkTreeNode 12 85 6 [1,0,0,0,4,2,0,0,0,0,3] [5] [] t2145 = true := by
  decide +kernel
def t613 : CertTree := (.branch false t2145 [(1,t2146),(2,t2147),(3,t2148),(6,t2149),(7,t2150),(8,t2151),(9,t2152)])
theorem t613_ok : checkTreeNode 12 85 5 [1,0,0,0,4,2,0,0,0,0,3] [] [] t613 = true := by
  dsimp only [t613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2145_ok,t2146_ok,t2147_ok,t2148_ok,t2149_ok,t2150_ok,t2151_ok,t2152_ok]
  decide +kernel
end Pure12L85
