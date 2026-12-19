import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210425 : CertTree := (.conflictDup 5 8 8 11)
theorem t210425_ok : checkTreeNode 12 85 17 [1,8,14,12,7,6,4,11,16,2,3] [] [] t210425 = true := by
  decide +kernel
def t210424 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210424_ok : checkTreeNode 12 85 17 [1,8,14,12,7,6,4,11,0,2,3] [16] [] t210424 = true := by
  decide +kernel
def t208904 : CertTree := (.branch false t210424 [(8,t210425)])
theorem t208904_ok : checkTreeNode 12 85 16 [1,8,14,12,7,6,4,11,0,2,3] [] [] t208904 = true := by
  dsimp only [t208904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210424_ok,t210425_ok]
  decide +kernel
def t203960 : CertTree := (.conflictDup 3 5 8 11)
theorem t203960_ok : checkTreeNode 12 85 15 [1,8,0,12,7,6,4,11,14,2,3] [] [] t203960 = true := by
  decide +kernel
def t203959 : CertTree := (.advance 6 8 t208904)
theorem t203959_ok : checkTreeNode 12 85 15 [1,8,14,12,7,6,4,11,0,2,3] [] [] t203959 = true := by
  dsimp only [t203959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208904_ok]
  decide +kernel
def t203958 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203958_ok : checkTreeNode 12 85 15 [1,8,0,12,7,6,4,11,0,2,3] [14] [] t203958 = true := by
  decide +kernel
def t203957 : CertTree := (.conflictDup 6 8 8 10)
theorem t203957_ok : checkTreeNode 12 85 15 [1,8,0,11,7,6,4,12,14,2,3] [] [] t203957 = true := by
  decide +kernel
def t203956 : CertTree := (.conflictDup 1 3 5 8)
theorem t203956_ok : checkTreeNode 12 85 15 [1,8,14,11,7,6,4,12,0,2,3] [] [] t203956 = true := by
  decide +kernel
def t203955 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203955_ok : checkTreeNode 12 85 15 [1,8,0,11,7,6,4,12,0,2,3] [14] [] t203955 = true := by
  decide +kernel
def t203954 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t203954_ok : checkTreeNode 12 85 15 [1,8,12,11,7,6,4,0,14,2,3] [] [] t203954 = true := by
  decide +kernel
def t203953 : CertTree := (.conflictDup 3 5 6 8)
theorem t203953_ok : checkTreeNode 12 85 15 [1,8,12,11,7,6,4,14,0,2,3] [] [] t203953 = true := by
  decide +kernel
def t203952 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t203952_ok : checkTreeNode 12 85 15 [1,8,12,11,7,6,4,0,0,2,3] [14] [] t203952 = true := by
  decide +kernel
def t203951 : CertTree := (.conflictDup 3 6 7 9)
theorem t203951_ok : checkTreeNode 12 85 15 [1,8,0,7,12,6,4,14,11,2,3] [] [] t203951 = true := by
  decide +kernel
def t203950 : CertTree := (.conflictDup 1 3 4 7)
theorem t203950_ok : checkTreeNode 12 85 15 [1,8,14,7,12,6,4,0,11,2,3] [] [] t203950 = true := by
  decide +kernel
def t203949 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203949_ok : checkTreeNode 12 85 15 [1,8,0,7,12,6,4,0,11,2,3] [14] [] t203949 = true := by
  decide +kernel
def t203948 : CertTree := (.conflictDup 1 4 7 10)
theorem t203948_ok : checkTreeNode 12 85 15 [1,8,12,7,0,6,4,14,11,2,3] [] [] t203948 = true := by
  decide +kernel
def t203947 : CertTree := (.conflictDup 1 3 4 6)
theorem t203947_ok : checkTreeNode 12 85 15 [1,8,12,7,14,6,4,0,11,2,3] [] [] t203947 = true := by
  decide +kernel
def t203946 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203946_ok : checkTreeNode 12 85 15 [1,8,12,7,0,6,4,0,11,2,3] [14] [] t203946 = true := by
  decide +kernel
def t203945 : CertTree := (.conflictDup 5 8 8 11)
theorem t203945_ok : checkTreeNode 12 85 15 [1,7,0,12,11,6,4,9,14,2,3] [] [] t203945 = true := by
  decide +kernel
def t203944 : CertTree := (.conflictDup 1 3 4 7)
theorem t203944_ok : checkTreeNode 12 85 15 [1,7,14,12,11,6,4,9,0,2,3] [] [] t203944 = true := by
  decide +kernel
def t203943 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203943_ok : checkTreeNode 12 85 15 [1,7,0,12,11,6,4,9,0,2,3] [14] [] t203943 = true := by
  decide +kernel
def t203942 : CertTree := (.conflictDup 5 8 8 11)
theorem t203942_ok : checkTreeNode 12 85 15 [1,7,0,11,12,6,4,9,14,2,3] [] [] t203942 = true := by
  decide +kernel
def t203941 : CertTree := (.conflictDup 0 3 4 7)
theorem t203941_ok : checkTreeNode 12 85 15 [1,7,14,11,12,6,4,9,0,2,3] [] [] t203941 = true := by
  decide +kernel
def t203940 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203940_ok : checkTreeNode 12 85 15 [1,7,0,11,12,6,4,9,0,2,3] [14] [] t203940 = true := by
  decide +kernel
def t203939 : CertTree := (.conflictDup 3 6 7 10)
theorem t203939_ok : checkTreeNode 12 85 15 [1,7,0,9,12,6,4,14,11,2,3] [] [] t203939 = true := by
  decide +kernel
def t203938 : CertTree := (.conflictDup 0 3 4 7)
theorem t203938_ok : checkTreeNode 12 85 15 [1,7,14,9,12,6,4,0,11,2,3] [] [] t203938 = true := by
  decide +kernel
def t203937 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203937_ok : checkTreeNode 12 85 15 [1,7,0,9,12,6,4,0,11,2,3] [14] [] t203937 = true := by
  decide +kernel
def t203936 : CertTree := (.conflictDup 0 4 6 9)
theorem t203936_ok : checkTreeNode 12 85 15 [1,7,12,9,0,6,4,14,11,2,3] [] [] t203936 = true := by
  decide +kernel
def t203935 : CertTree := (.conflictDup 0 3 4 6)
theorem t203935_ok : checkTreeNode 12 85 15 [1,7,12,9,14,6,4,0,11,2,3] [] [] t203935 = true := by
  decide +kernel
def t203934 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203934_ok : checkTreeNode 12 85 15 [1,7,12,9,0,6,4,0,11,2,3] [14] [] t203934 = true := by
  decide +kernel
def t191936 : CertTree := (.branch false t203958 [(2,t203959),(8,t203960)])
theorem t191936_ok : checkTreeNode 12 85 14 [1,8,0,12,7,6,4,11,0,2,3] [] [] t191936 = true := by
  dsimp only [t191936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203958_ok,t203959_ok,t203960_ok]
  decide +kernel
def t191935 : CertTree := (.branch false t203955 [(2,t203956),(8,t203957)])
theorem t191935_ok : checkTreeNode 12 85 14 [1,8,0,11,7,6,4,12,0,2,3] [] [] t191935 = true := by
  dsimp only [t191935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203955_ok,t203956_ok,t203957_ok]
  decide +kernel
def t191934 : CertTree := (.branch false t203952 [(7,t203953),(8,t203954)])
theorem t191934_ok : checkTreeNode 12 85 14 [1,8,12,11,7,6,4,0,0,2,3] [] [] t191934 = true := by
  dsimp only [t191934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203952_ok,t203953_ok,t203954_ok]
  decide +kernel
def t191933 : CertTree := (.conflictDup 2 5 7 11)
theorem t191933_ok : checkTreeNode 12 85 14 [1,0,8,7,12,6,4,13,9,2,3] [] [] t191933 = true := by
  decide +kernel
def t191932 : CertTree := (.conflictDup 0 2 8 11)
theorem t191932_ok : checkTreeNode 12 85 14 [1,13,8,7,12,6,4,0,9,2,3] [] [] t191932 = true := by
  decide +kernel
def t191931 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191931_ok : checkTreeNode 12 85 14 [1,0,8,7,12,6,4,0,9,2,3] [13] [] t191931 = true := by
  decide +kernel
def t191930 : CertTree := (.branch false t203949 [(2,t203950),(7,t203951)])
theorem t191930_ok : checkTreeNode 12 85 14 [1,8,0,7,12,6,4,0,11,2,3] [] [] t191930 = true := by
  dsimp only [t191930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203949_ok,t203950_ok,t203951_ok]
  decide +kernel
def t191929 : CertTree := (.branch false t203946 [(4,t203947),(7,t203948)])
theorem t191929_ok : checkTreeNode 12 85 14 [1,8,12,7,0,6,4,0,11,2,3] [] [] t191929 = true := by
  dsimp only [t191929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203946_ok,t203947_ok,t203948_ok]
  decide +kernel
def t191928 : CertTree := (.conflictDup 4 6 8 11)
theorem t191928_ok : checkTreeNode 12 85 14 [1,8,0,7,12,6,4,11,13,2,3] [] [] t191928 = true := by
  decide +kernel
def t191927 : CertTree := (.conflictDup 1 3 5 8)
theorem t191927_ok : checkTreeNode 12 85 14 [1,8,13,7,12,6,4,11,0,2,3] [] [] t191927 = true := by
  decide +kernel
def t191926 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191926_ok : checkTreeNode 12 85 14 [1,8,0,7,12,6,4,11,0,2,3] [13] [] t191926 = true := by
  decide +kernel
def t191925 : CertTree := (.conflictDup 3 5 8 11)
theorem t191925_ok : checkTreeNode 12 85 14 [1,8,0,7,11,6,4,12,13,2,3] [] [] t191925 = true := by
  decide +kernel
def t191924 : CertTree := (.conflictDup 0 3 5 8)
theorem t191924_ok : checkTreeNode 12 85 14 [1,8,13,7,11,6,4,12,0,2,3] [] [] t191924 = true := by
  decide +kernel
def t191923 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191923_ok : checkTreeNode 12 85 14 [1,8,0,7,11,6,4,12,0,2,3] [13] [] t191923 = true := by
  decide +kernel
def t191922 : CertTree := (.conflictDup 6 8 8 11)
theorem t191922_ok : checkTreeNode 12 85 14 [1,8,11,7,0,6,4,13,12,2,3] [] [] t191922 = true := by
  decide +kernel
def t191921 : CertTree := (.conflictDup 1 3 4 6)
theorem t191921_ok : checkTreeNode 12 85 14 [1,8,11,7,13,6,4,0,12,2,3] [] [] t191921 = true := by
  decide +kernel
def t191920 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t191920_ok : checkTreeNode 12 85 14 [1,8,11,7,0,6,4,0,12,2,3] [13] [] t191920 = true := by
  decide +kernel
def t191919 : CertTree := (.conflictDup 2 4 8 11)
theorem t191919_ok : checkTreeNode 12 85 14 [1,8,11,7,0,6,4,12,13,2,3] [] [] t191919 = true := by
  decide +kernel
def t191918 : CertTree := (.conflictDup 1 3 4 6)
theorem t191918_ok : checkTreeNode 12 85 14 [1,8,11,7,13,6,4,12,0,2,3] [] [] t191918 = true := by
  decide +kernel
def t191917 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191917_ok : checkTreeNode 12 85 14 [1,8,11,7,0,6,4,12,0,2,3] [13] [] t191917 = true := by
  decide +kernel
def t191916 : CertTree := (.conflictDup 2 5 7 11)
theorem t191916_ok : checkTreeNode 12 85 14 [1,0,7,8,12,6,4,13,9,2,3] [] [] t191916 = true := by
  decide +kernel
def t191915 : CertTree := (.conflictDup 0 2 8 11)
theorem t191915_ok : checkTreeNode 12 85 14 [1,13,7,8,12,6,4,0,9,2,3] [] [] t191915 = true := by
  decide +kernel
def t191914 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191914_ok : checkTreeNode 12 85 14 [1,0,7,8,12,6,4,0,9,2,3] [13] [] t191914 = true := by
  decide +kernel
def t191913 : CertTree := (.conflictDup 1 3 8 10)
theorem t191913_ok : checkTreeNode 12 85 14 [1,8,7,12,11,6,4,0,13,2,3] [] [] t191913 = true := by
  decide +kernel
def t191912 : CertTree := (.conflictDup 4 6 6 8)
theorem t191912_ok : checkTreeNode 12 85 14 [1,8,7,12,11,6,4,13,0,2,3] [] [] t191912 = true := by
  decide +kernel
def t191911 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t191911_ok : checkTreeNode 12 85 14 [1,8,7,12,11,6,4,0,0,2,3] [13] [] t191911 = true := by
  decide +kernel
def t191910 : CertTree := (.branch false t203943 [(2,t203944),(8,t203945)])
theorem t191910_ok : checkTreeNode 12 85 14 [1,7,0,12,11,6,4,9,0,2,3] [] [] t191910 = true := by
  dsimp only [t191910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203943_ok,t203944_ok,t203945_ok]
  decide +kernel
def t191909 : CertTree := (.branch false t203940 [(2,t203941),(8,t203942)])
theorem t191909_ok : checkTreeNode 12 85 14 [1,7,0,11,12,6,4,9,0,2,3] [] [] t191909 = true := by
  dsimp only [t191909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203940_ok,t203941_ok,t203942_ok]
  decide +kernel
def t191908 : CertTree := (.conflictDup 6 8 8 11)
theorem t191908_ok : checkTreeNode 12 85 14 [1,7,0,11,9,6,4,13,12,2,3] [] [] t191908 = true := by
  decide +kernel
def t191907 : CertTree := (.conflictDup 1 3 3 5)
theorem t191907_ok : checkTreeNode 12 85 14 [1,7,13,11,9,6,4,0,12,2,3] [] [] t191907 = true := by
  decide +kernel
def t191906 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t191906_ok : checkTreeNode 12 85 14 [1,7,0,11,9,6,4,0,12,2,3] [13] [] t191906 = true := by
  decide +kernel
def t191905 : CertTree := (.conflictDup 4 6 8 10)
theorem t191905_ok : checkTreeNode 12 85 14 [1,7,0,11,9,6,4,12,13,2,3] [] [] t191905 = true := by
  decide +kernel
def t191904 : CertTree := (.conflictDup 1 4 4 8)
theorem t191904_ok : checkTreeNode 12 85 14 [1,7,13,11,9,6,4,12,0,2,3] [] [] t191904 = true := by
  decide +kernel
def t191903 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191903_ok : checkTreeNode 12 85 14 [1,7,0,11,9,6,4,12,0,2,3] [13] [] t191903 = true := by
  decide +kernel
def t191902 : CertTree := (.branch false t203937 [(2,t203938),(7,t203939)])
theorem t191902_ok : checkTreeNode 12 85 14 [1,7,0,9,12,6,4,0,11,2,3] [] [] t191902 = true := by
  dsimp only [t191902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203937_ok,t203938_ok,t203939_ok]
  decide +kernel
def t191901 : CertTree := (.branch false t203934 [(4,t203935),(7,t203936)])
theorem t191901_ok : checkTreeNode 12 85 14 [1,7,12,9,0,6,4,0,11,2,3] [] [] t191901 = true := by
  dsimp only [t191901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203934_ok,t203935_ok,t203936_ok]
  decide +kernel
def t191900 : CertTree := (.conflictDup 3 6 7 11)
theorem t191900_ok : checkTreeNode 12 85 14 [1,7,0,9,13,6,4,11,12,2,3] [] [] t191900 = true := by
  decide +kernel
def t191899 : CertTree := (.conflictDup 1 4 6 10)
theorem t191899_ok : checkTreeNode 12 85 14 [1,7,13,9,0,6,4,11,12,2,3] [] [] t191899 = true := by
  decide +kernel
def t191898 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t191898_ok : checkTreeNode 12 85 14 [1,7,0,9,0,6,4,11,12,2,3] [13] [] t191898 = true := by
  decide +kernel
def t191897 : CertTree := (.conflictDup 3 7 7 11)
theorem t191897_ok : checkTreeNode 12 85 14 [1,7,0,9,11,6,4,12,13,2,3] [] [] t191897 = true := by
  decide +kernel
def t191896 : CertTree := (.conflictDup 2 4 5 8)
theorem t191896_ok : checkTreeNode 12 85 14 [1,7,13,9,11,6,4,12,0,2,3] [] [] t191896 = true := by
  decide +kernel
def t191895 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191895_ok : checkTreeNode 12 85 14 [1,7,0,9,11,6,4,12,0,2,3] [13] [] t191895 = true := by
  decide +kernel
def t191894 : CertTree := (.conflictDup 6 8 8 11)
theorem t191894_ok : checkTreeNode 12 85 14 [1,7,11,9,0,6,4,13,12,2,3] [] [] t191894 = true := by
  decide +kernel
def t191893 : CertTree := (.conflictDup 0 3 4 6)
theorem t191893_ok : checkTreeNode 12 85 14 [1,7,11,9,13,6,4,0,12,2,3] [] [] t191893 = true := by
  decide +kernel
def t191892 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t191892_ok : checkTreeNode 12 85 14 [1,7,11,9,0,6,4,0,12,2,3] [13] [] t191892 = true := by
  decide +kernel
def t191891 : CertTree := (.conflictDup 1 3 8 11)
theorem t191891_ok : checkTreeNode 12 85 14 [1,7,11,9,0,6,4,12,13,2,3] [] [] t191891 = true := by
  decide +kernel
def t191890 : CertTree := (.conflictDup 3 5 5 8)
theorem t191890_ok : checkTreeNode 12 85 14 [1,7,11,9,13,6,4,12,0,2,3] [] [] t191890 = true := by
  decide +kernel
def t191889 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t191889_ok : checkTreeNode 12 85 14 [1,7,11,9,0,6,4,12,0,2,3] [13] [] t191889 = true := by
  decide +kernel
def t191888 : CertTree := (.conflictDup 4 6 8 11)
theorem t191888_ok : checkTreeNode 12 85 14 [1,7,9,0,12,6,4,11,13,2,3] [] [] t191888 = true := by
  decide +kernel
def t191887 : CertTree := (.conflictDup 2 4 4 7)
theorem t191887_ok : checkTreeNode 12 85 14 [1,7,9,13,12,6,4,11,0,2,3] [] [] t191887 = true := by
  decide +kernel
def t191886 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t191886_ok : checkTreeNode 12 85 14 [1,7,9,0,12,6,4,11,0,2,3] [13] [] t191886 = true := by
  decide +kernel
def t191885 : CertTree := (.conflictDup 4 6 8 11)
theorem t191885_ok : checkTreeNode 12 85 14 [1,7,9,11,12,6,4,0,13,2,3] [] [] t191885 = true := by
  decide +kernel
def t191884 : CertTree := (.conflictDup 0 3 6 8)
theorem t191884_ok : checkTreeNode 12 85 14 [1,7,9,11,12,6,4,13,0,2,3] [] [] t191884 = true := by
  decide +kernel
def t191883 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t191883_ok : checkTreeNode 12 85 14 [1,7,9,11,12,6,4,0,0,2,3] [13] [] t191883 = true := by
  decide +kernel
def t167779 : CertTree := (.conflictDup 4 7 8 11)
theorem t167779_ok : checkTreeNode 12 85 13 [1,8,0,0,7,6,4,11,12,2,3] [] [] t167779 = true := by
  decide +kernel
def t167778 : CertTree := (.advance 4 6 t191936)
theorem t167778_ok : checkTreeNode 12 85 13 [1,8,0,12,7,6,4,11,0,2,3] [] [] t167778 = true := by
  dsimp only [t167778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191936_ok]
  decide +kernel
def t167777 : CertTree := (.conflictDup 0 3 5 8)
theorem t167777_ok : checkTreeNode 12 85 13 [1,8,12,0,7,6,4,11,0,2,3] [] [] t167777 = true := by
  decide +kernel
def t167776 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t167776_ok : checkTreeNode 12 85 13 [1,8,0,0,7,6,4,11,0,2,3] [12] [] t167776 = true := by
  decide +kernel
def t167775 : CertTree := (.conflictDup 4 7 8 11)
theorem t167775_ok : checkTreeNode 12 85 13 [1,8,0,11,7,6,4,0,12,2,3] [] [] t167775 = true := by
  decide +kernel
def t167774 : CertTree := (.advance 4 6 t191935)
theorem t167774_ok : checkTreeNode 12 85 13 [1,8,0,11,7,6,4,12,0,2,3] [] [] t167774 = true := by
  dsimp only [t167774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191935_ok]
  decide +kernel
def t167773 : CertTree := (.advance 4 6 t191934)
theorem t167773_ok : checkTreeNode 12 85 13 [1,8,12,11,7,6,4,0,0,2,3] [] [] t167773 = true := by
  dsimp only [t167773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191934_ok]
  decide +kernel
def t167772 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167772_ok : checkTreeNode 12 85 13 [1,8,0,11,7,6,4,0,0,2,3] [12] [] t167772 = true := by
  decide +kernel
def t167771 : CertTree := (.conflictDup 4 7 8 11)
theorem t167771_ok : checkTreeNode 12 85 13 [1,8,11,0,7,6,4,0,12,2,3] [] [] t167771 = true := by
  decide +kernel
def t167770 : CertTree := (.dual 10000 [(3333,p 0xb4a42908),(3334,p 0x2108)] [])
theorem t167770_ok : checkTreeNode 12 85 13 [1,8,11,0,7,6,4,12,0,2,3] [] [] t167770 = true := by
  decide +kernel
def t167769 : CertTree := (.conflictDup 1 3 3 5)
theorem t167769_ok : checkTreeNode 12 85 13 [1,8,11,12,7,6,4,0,0,2,3] [] [] t167769 = true := by
  decide +kernel
def t167768 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t167768_ok : checkTreeNode 12 85 13 [1,8,11,0,7,6,4,0,0,2,3] [12] [] t167768 = true := by
  decide +kernel
def t167767 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t167767_ok : checkTreeNode 12 85 13 [1,0,8,7,0,6,4,12,9,2,3] [] [] t167767 = true := by
  decide +kernel
def t167766 : CertTree := (.branch false t191931 [(1,t191932),(7,t191933)])
theorem t167766_ok : checkTreeNode 12 85 13 [1,0,8,7,12,6,4,0,9,2,3] [] [] t167766 = true := by
  dsimp only [t167766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191931_ok,t191932_ok,t191933_ok]
  decide +kernel
def t167765 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t167765_ok : checkTreeNode 12 85 13 [1,12,8,7,0,6,4,0,9,2,3] [] [] t167765 = true := by
  decide +kernel
def t167764 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t167764_ok : checkTreeNode 12 85 13 [1,0,8,7,0,6,4,0,9,2,3] [12] [] t167764 = true := by
  decide +kernel
def t167763 : CertTree := (.conflictDup 6 8 8 11)
theorem t167763_ok : checkTreeNode 12 85 13 [1,8,0,7,0,6,4,12,11,2,3] [] [] t167763 = true := by
  decide +kernel
def t167762 : CertTree := (.advance 8 10 t191930)
theorem t167762_ok : checkTreeNode 12 85 13 [1,8,0,7,12,6,4,0,11,2,3] [] [] t167762 = true := by
  dsimp only [t167762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191930_ok]
  decide +kernel
def t167761 : CertTree := (.advance 8 10 t191929)
theorem t167761_ok : checkTreeNode 12 85 13 [1,8,12,7,0,6,4,0,11,2,3] [] [] t167761 = true := by
  dsimp only [t167761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191929_ok]
  decide +kernel
def t167760 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t167760_ok : checkTreeNode 12 85 13 [1,8,0,7,0,6,4,0,11,2,3] [12] [] t167760 = true := by
  decide +kernel
def t167759 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t167759_ok : checkTreeNode 12 85 13 [1,8,0,7,0,6,4,11,12,2,3] [] [] t167759 = true := by
  decide +kernel
def t167758 : CertTree := (.branch false t191926 [(2,t191927),(8,t191928)])
theorem t167758_ok : checkTreeNode 12 85 13 [1,8,0,7,12,6,4,11,0,2,3] [] [] t167758 = true := by
  dsimp only [t167758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191926_ok,t191927_ok,t191928_ok]
  decide +kernel
def t167757 : CertTree := (.conflictDup 0 3 5 8)
theorem t167757_ok : checkTreeNode 12 85 13 [1,8,12,7,0,6,4,11,0,2,3] [] [] t167757 = true := by
  decide +kernel
def t167756 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167756_ok : checkTreeNode 12 85 13 [1,8,0,7,0,6,4,11,0,2,3] [12] [] t167756 = true := by
  decide +kernel
def t167755 : CertTree := (.conflictDup 4 6 8 11)
theorem t167755_ok : checkTreeNode 12 85 13 [1,8,0,7,11,6,4,0,12,2,3] [] [] t167755 = true := by
  decide +kernel
def t167754 : CertTree := (.branch false t191923 [(2,t191924),(8,t191925)])
theorem t167754_ok : checkTreeNode 12 85 13 [1,8,0,7,11,6,4,12,0,2,3] [] [] t167754 = true := by
  dsimp only [t167754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191923_ok,t191924_ok,t191925_ok]
  decide +kernel
def t167753 : CertTree := (.conflictDup 0 3 4 7)
theorem t167753_ok : checkTreeNode 12 85 13 [1,8,12,7,11,6,4,0,0,2,3] [] [] t167753 = true := by
  decide +kernel
def t167752 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167752_ok : checkTreeNode 12 85 13 [1,8,0,7,11,6,4,0,0,2,3] [12] [] t167752 = true := by
  decide +kernel
def t167751 : CertTree := (.branch false t191920 [(4,t191921),(7,t191922)])
theorem t167751_ok : checkTreeNode 12 85 13 [1,8,11,7,0,6,4,0,12,2,3] [] [] t167751 = true := by
  dsimp only [t167751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191920_ok,t191921_ok,t191922_ok]
  decide +kernel
def t167750 : CertTree := (.branch false t191917 [(4,t191918),(8,t191919)])
theorem t167750_ok : checkTreeNode 12 85 13 [1,8,11,7,0,6,4,12,0,2,3] [] [] t167750 = true := by
  dsimp only [t167750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191917_ok,t191918_ok,t191919_ok]
  decide +kernel
def t167749 : CertTree := (.conflictDup 2 4 4 6)
theorem t167749_ok : checkTreeNode 12 85 13 [1,8,11,7,12,6,4,0,0,2,3] [] [] t167749 = true := by
  decide +kernel
def t167748 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167748_ok : checkTreeNode 12 85 13 [1,8,11,7,0,6,4,0,0,2,3] [12] [] t167748 = true := by
  decide +kernel
def t167747 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t167747_ok : checkTreeNode 12 85 13 [1,0,7,8,0,6,4,12,9,2,3] [] [] t167747 = true := by
  decide +kernel
def t167746 : CertTree := (.branch false t191914 [(1,t191915),(7,t191916)])
theorem t167746_ok : checkTreeNode 12 85 13 [1,0,7,8,12,6,4,0,9,2,3] [] [] t167746 = true := by
  dsimp only [t167746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191914_ok,t191915_ok,t191916_ok]
  decide +kernel
def t167745 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t167745_ok : checkTreeNode 12 85 13 [1,12,7,8,0,6,4,0,9,2,3] [] [] t167745 = true := by
  decide +kernel
def t167744 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t167744_ok : checkTreeNode 12 85 13 [1,0,7,8,0,6,4,0,9,2,3] [12] [] t167744 = true := by
  decide +kernel
def t167743 : CertTree := (.conflictDup 4 6 8 11)
theorem t167743_ok : checkTreeNode 12 85 13 [1,8,7,0,11,6,4,0,12,2,3] [] [] t167743 = true := by
  decide +kernel
def t167742 : CertTree := (.conflictDup 0 3 6 8)
theorem t167742_ok : checkTreeNode 12 85 13 [1,8,7,0,11,6,4,12,0,2,3] [] [] t167742 = true := by
  decide +kernel
def t167741 : CertTree := (.branch false t191911 [(7,t191912),(8,t191913)])
theorem t167741_ok : checkTreeNode 12 85 13 [1,8,7,12,11,6,4,0,0,2,3] [] [] t167741 = true := by
  dsimp only [t167741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191911_ok,t191912_ok,t191913_ok]
  decide +kernel
def t167740 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t167740_ok : checkTreeNode 12 85 13 [1,8,7,0,11,6,4,0,0,2,3] [12] [] t167740 = true := by
  decide +kernel
def t167739 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t167739_ok : checkTreeNode 12 85 13 [1,8,7,11,0,6,4,0,12,2,3] [] [] t167739 = true := by
  decide +kernel
def t167738 : CertTree := (.conflictDup 0 3 6 8)
theorem t167738_ok : checkTreeNode 12 85 13 [1,8,7,11,0,6,4,12,0,2,3] [] [] t167738 = true := by
  decide +kernel
def t167737 : CertTree := (.conflictDup 2 4 4 6)
theorem t167737_ok : checkTreeNode 12 85 13 [1,8,7,11,12,6,4,0,0,2,3] [] [] t167737 = true := by
  decide +kernel
def t167736 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167736_ok : checkTreeNode 12 85 13 [1,8,7,11,0,6,4,0,0,2,3] [12] [] t167736 = true := by
  decide +kernel
def t167735 : CertTree := (.conflictDup 4 6 8 11)
theorem t167735_ok : checkTreeNode 12 85 13 [1,7,0,0,11,6,4,9,12,2,3] [] [] t167735 = true := by
  decide +kernel
def t167734 : CertTree := (.advance 6 8 t191910)
theorem t167734_ok : checkTreeNode 12 85 13 [1,7,0,12,11,6,4,9,0,2,3] [] [] t167734 = true := by
  dsimp only [t167734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191910_ok]
  decide +kernel
def t167733 : CertTree := (.conflictDup 1 3 5 8)
theorem t167733_ok : checkTreeNode 12 85 13 [1,7,12,0,11,6,4,9,0,2,3] [] [] t167733 = true := by
  decide +kernel
def t167732 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t167732_ok : checkTreeNode 12 85 13 [1,7,0,0,11,6,4,9,0,2,3] [12] [] t167732 = true := by
  decide +kernel
def t167731 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t167731_ok : checkTreeNode 12 85 13 [1,7,0,11,0,6,4,9,12,2,3] [] [] t167731 = true := by
  decide +kernel
def t167730 : CertTree := (.advance 6 8 t191909)
theorem t167730_ok : checkTreeNode 12 85 13 [1,7,0,11,12,6,4,9,0,2,3] [] [] t167730 = true := by
  dsimp only [t167730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191909_ok]
  decide +kernel
def t167729 : CertTree := (.conflictDup 1 3 5 8)
theorem t167729_ok : checkTreeNode 12 85 13 [1,7,12,11,0,6,4,9,0,2,3] [] [] t167729 = true := by
  decide +kernel
def t167728 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167728_ok : checkTreeNode 12 85 13 [1,7,0,11,0,6,4,9,0,2,3] [12] [] t167728 = true := by
  decide +kernel
def t167727 : CertTree := (.branch false t191906 [(2,t191907),(7,t191908)])
theorem t167727_ok : checkTreeNode 12 85 13 [1,7,0,11,9,6,4,0,12,2,3] [] [] t167727 = true := by
  dsimp only [t167727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191906_ok,t191907_ok,t191908_ok]
  decide +kernel
def t167726 : CertTree := (.branch false t191903 [(2,t191904),(8,t191905)])
theorem t167726_ok : checkTreeNode 12 85 13 [1,7,0,11,9,6,4,12,0,2,3] [] [] t167726 = true := by
  dsimp only [t167726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191903_ok,t191904_ok,t191905_ok]
  decide +kernel
def t167725 : CertTree := (.conflictDup 1 3 4 7)
theorem t167725_ok : checkTreeNode 12 85 13 [1,7,12,11,9,6,4,0,0,2,3] [] [] t167725 = true := by
  decide +kernel
def t167724 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167724_ok : checkTreeNode 12 85 13 [1,7,0,11,9,6,4,0,0,2,3] [12] [] t167724 = true := by
  decide +kernel
def t167723 : CertTree := (.conflictDup 6 8 8 11)
theorem t167723_ok : checkTreeNode 12 85 13 [1,7,0,9,0,6,4,12,11,2,3] [] [] t167723 = true := by
  decide +kernel
def t167722 : CertTree := (.advance 8 10 t191902)
theorem t167722_ok : checkTreeNode 12 85 13 [1,7,0,9,12,6,4,0,11,2,3] [] [] t167722 = true := by
  dsimp only [t167722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191902_ok]
  decide +kernel
def t167721 : CertTree := (.advance 8 10 t191901)
theorem t167721_ok : checkTreeNode 12 85 13 [1,7,12,9,0,6,4,0,11,2,3] [] [] t167721 = true := by
  dsimp only [t167721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191901_ok]
  decide +kernel
def t167720 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t167720_ok : checkTreeNode 12 85 13 [1,7,0,9,0,6,4,0,11,2,3] [12] [] t167720 = true := by
  decide +kernel
def t167719 : CertTree := (.branch false t191898 [(2,t191899),(4,t191900)])
theorem t167719_ok : checkTreeNode 12 85 13 [1,7,0,9,0,6,4,11,12,2,3] [] [] t167719 = true := by
  dsimp only [t167719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191898_ok,t191899_ok,t191900_ok]
  decide +kernel
def t167718 : CertTree := (.conflictDup 3 5 5 8)
theorem t167718_ok : checkTreeNode 12 85 13 [1,7,0,9,12,6,4,11,0,2,3] [] [] t167718 = true := by
  decide +kernel
def t167717 : CertTree := (.conflictDup 2 4 5 8)
theorem t167717_ok : checkTreeNode 12 85 13 [1,7,12,9,0,6,4,11,0,2,3] [] [] t167717 = true := by
  decide +kernel
def t167716 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167716_ok : checkTreeNode 12 85 13 [1,7,0,9,0,6,4,11,0,2,3] [12] [] t167716 = true := by
  decide +kernel
def t167715 : CertTree := (.conflictDup 4 6 8 11)
theorem t167715_ok : checkTreeNode 12 85 13 [1,7,0,9,11,6,4,0,12,2,3] [] [] t167715 = true := by
  decide +kernel
def t167714 : CertTree := (.branch false t191895 [(2,t191896),(8,t191897)])
theorem t167714_ok : checkTreeNode 12 85 13 [1,7,0,9,11,6,4,12,0,2,3] [] [] t167714 = true := by
  dsimp only [t167714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191895_ok,t191896_ok,t191897_ok]
  decide +kernel
def t167713 : CertTree := (.conflictDup 2 4 4 7)
theorem t167713_ok : checkTreeNode 12 85 13 [1,7,12,9,11,6,4,0,0,2,3] [] [] t167713 = true := by
  decide +kernel
def t167712 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167712_ok : checkTreeNode 12 85 13 [1,7,0,9,11,6,4,0,0,2,3] [12] [] t167712 = true := by
  decide +kernel
def t167711 : CertTree := (.branch false t191892 [(4,t191893),(7,t191894)])
theorem t167711_ok : checkTreeNode 12 85 13 [1,7,11,9,0,6,4,0,12,2,3] [] [] t167711 = true := by
  dsimp only [t167711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191892_ok,t191893_ok,t191894_ok]
  decide +kernel
def t167710 : CertTree := (.branch false t191889 [(4,t191890),(8,t191891)])
theorem t167710_ok : checkTreeNode 12 85 13 [1,7,11,9,0,6,4,12,0,2,3] [] [] t167710 = true := by
  dsimp only [t167710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191889_ok,t191890_ok,t191891_ok]
  decide +kernel
def t167709 : CertTree := (.conflictDup 1 3 4 6)
theorem t167709_ok : checkTreeNode 12 85 13 [1,7,11,9,12,6,4,0,0,2,3] [] [] t167709 = true := by
  decide +kernel
def t167708 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167708_ok : checkTreeNode 12 85 13 [1,7,11,9,0,6,4,0,0,2,3] [12] [] t167708 = true := by
  decide +kernel
def t167707 : CertTree := (.conflictDup 0 3 8 11)
theorem t167707_ok : checkTreeNode 12 85 13 [1,7,9,0,0,6,4,11,12,2,3] [] [] t167707 = true := by
  decide +kernel
def t167706 : CertTree := (.branch false t191886 [(3,t191887),(8,t191888)])
theorem t167706_ok : checkTreeNode 12 85 13 [1,7,9,0,12,6,4,11,0,2,3] [] [] t167706 = true := by
  dsimp only [t167706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191886_ok,t191887_ok,t191888_ok]
  decide +kernel
def t167705 : CertTree := (.conflictDup 2 4 5 8)
theorem t167705_ok : checkTreeNode 12 85 13 [1,7,9,12,0,6,4,11,0,2,3] [] [] t167705 = true := by
  decide +kernel
def t167704 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t167704_ok : checkTreeNode 12 85 13 [1,7,9,0,0,6,4,11,0,2,3] [12] [] t167704 = true := by
  decide +kernel
def t167703 : CertTree := (.conflictDup 0 3 8 11)
theorem t167703_ok : checkTreeNode 12 85 13 [1,7,9,11,0,6,4,0,12,2,3] [] [] t167703 = true := by
  decide +kernel
def t167702 : CertTree := (.conflictDup 1 3 6 8)
theorem t167702_ok : checkTreeNode 12 85 13 [1,7,9,11,0,6,4,12,0,2,3] [] [] t167702 = true := by
  decide +kernel
def t167701 : CertTree := (.branch false t191883 [(7,t191884),(8,t191885)])
theorem t167701_ok : checkTreeNode 12 85 13 [1,7,9,11,12,6,4,0,0,2,3] [] [] t167701 = true := by
  dsimp only [t167701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191883_ok,t191884_ok,t191885_ok]
  decide +kernel
def t167700 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167700_ok : checkTreeNode 12 85 13 [1,7,9,11,0,6,4,0,0,2,3] [12] [] t167700 = true := by
  decide +kernel
def t132155 : CertTree := (.conflictDup 4 6 8 10)
theorem t132155_ok : checkTreeNode 12 85 12 [1,8,0,0,7,6,4,0,11,2,3] [] [] t132155 = true := by
  decide +kernel
def t132154 : CertTree := (.branch false t167776 [(2,t167777),(3,t167778),(8,t167779)])
theorem t132154_ok : checkTreeNode 12 85 12 [1,8,0,0,7,6,4,11,0,2,3] [] [] t132154 = true := by
  dsimp only [t132154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167776_ok,t167777_ok,t167778_ok,t167779_ok]
  decide +kernel
def t132153 : CertTree := (.branch false t167772 [(2,t167773),(7,t167774),(8,t167775)])
theorem t132153_ok : checkTreeNode 12 85 12 [1,8,0,11,7,6,4,0,0,2,3] [] [] t132153 = true := by
  dsimp only [t132153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167772_ok,t167773_ok,t167774_ok,t167775_ok]
  decide +kernel
def t132152 : CertTree := (.branch false t167768 [(3,t167769),(7,t167770),(8,t167771)])
theorem t132152_ok : checkTreeNode 12 85 12 [1,8,11,0,7,6,4,0,0,2,3] [] [] t132152 = true := by
  dsimp only [t132152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167768_ok,t167769_ok,t167770_ok,t167771_ok]
  decide +kernel
def t132151 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t132151_ok : checkTreeNode 12 85 12 [1,8,0,0,7,6,4,0,0,2,3] [11] [] t132151 = true := by
  decide +kernel
def t132150 : CertTree := (.branch false t167764 [(1,t167765),(4,t167766),(7,t167767)])
theorem t132150_ok : checkTreeNode 12 85 12 [1,0,8,7,0,6,4,0,9,2,3] [] [] t132150 = true := by
  dsimp only [t132150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167764_ok,t167765_ok,t167766_ok,t167767_ok]
  decide +kernel
def t132149 : CertTree := (.conflictDup 6 8 8 10)
theorem t132149_ok : checkTreeNode 12 85 12 [1,0,8,7,0,6,4,9,11,2,3] [] [] t132149 = true := by
  decide +kernel
def t132148 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t132148_ok : checkTreeNode 12 85 12 [1,0,8,7,11,6,4,9,0,2,3] [] [] t132148 = true := by
  decide +kernel
def t132147 : CertTree := (.conflictDup 1 3 5 8)
theorem t132147_ok : checkTreeNode 12 85 12 [1,11,8,7,0,6,4,9,0,2,3] [] [] t132147 = true := by
  decide +kernel
def t132146 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t132146_ok : checkTreeNode 12 85 12 [1,0,8,7,0,6,4,9,0,2,3] [11] [] t132146 = true := by
  decide +kernel
def t132145 : CertTree := (.branch false t167760 [(2,t167761),(4,t167762),(7,t167763)])
theorem t132145_ok : checkTreeNode 12 85 12 [1,8,0,7,0,6,4,0,11,2,3] [] [] t132145 = true := by
  dsimp only [t132145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167760_ok,t167761_ok,t167762_ok,t167763_ok]
  decide +kernel
def t132144 : CertTree := (.branch false t167756 [(2,t167757),(4,t167758),(8,t167759)])
theorem t132144_ok : checkTreeNode 12 85 12 [1,8,0,7,0,6,4,11,0,2,3] [] [] t132144 = true := by
  dsimp only [t132144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167756_ok,t167757_ok,t167758_ok,t167759_ok]
  decide +kernel
def t132143 : CertTree := (.branch false t167752 [(2,t167753),(7,t167754),(8,t167755)])
theorem t132143_ok : checkTreeNode 12 85 12 [1,8,0,7,11,6,4,0,0,2,3] [] [] t132143 = true := by
  dsimp only [t132143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167752_ok,t167753_ok,t167754_ok,t167755_ok]
  decide +kernel
def t132142 : CertTree := (.branch false t167748 [(4,t167749),(7,t167750),(8,t167751)])
theorem t132142_ok : checkTreeNode 12 85 12 [1,8,11,7,0,6,4,0,0,2,3] [] [] t132142 = true := by
  dsimp only [t132142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167748_ok,t167749_ok,t167750_ok,t167751_ok]
  decide +kernel
def t132141 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t132141_ok : checkTreeNode 12 85 12 [1,8,0,7,0,6,4,0,0,2,3] [11] [] t132141 = true := by
  decide +kernel
def t132140 : CertTree := (.conflictDup 2 4 8 11)
theorem t132140_ok : checkTreeNode 12 85 12 [1,0,7,9,0,6,4,8,11,2,3] [] [] t132140 = true := by
  decide +kernel
def t132139 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t132139_ok : checkTreeNode 12 85 12 [1,0,7,9,11,6,4,8,0,2,3] [] [] t132139 = true := by
  decide +kernel
def t132138 : CertTree := (.conflictDup 0 2 6 8)
theorem t132138_ok : checkTreeNode 12 85 12 [1,11,7,9,0,6,4,8,0,2,3] [] [] t132138 = true := by
  decide +kernel
def t132137 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t132137_ok : checkTreeNode 12 85 12 [1,0,7,9,0,6,4,8,0,2,3] [11] [] t132137 = true := by
  decide +kernel
def t132136 : CertTree := (.conflictDup 6 8 8 10)
theorem t132136_ok : checkTreeNode 12 85 12 [1,0,7,0,8,6,4,9,11,2,3] [] [] t132136 = true := by
  decide +kernel
def t132135 : CertTree := (.conflictDup 3 5 5 8)
theorem t132135_ok : checkTreeNode 12 85 12 [1,0,7,11,8,6,4,9,0,2,3] [] [] t132135 = true := by
  decide +kernel
def t132134 : CertTree := (.conflictDup 0 3 5 8)
theorem t132134_ok : checkTreeNode 12 85 12 [1,11,7,0,8,6,4,9,0,2,3] [] [] t132134 = true := by
  decide +kernel
def t132133 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t132133_ok : checkTreeNode 12 85 12 [1,0,7,0,8,6,4,9,0,2,3] [11] [] t132133 = true := by
  decide +kernel
def t132132 : CertTree := (.branch false t167744 [(1,t167745),(4,t167746),(7,t167747)])
theorem t132132_ok : checkTreeNode 12 85 12 [1,0,7,8,0,6,4,0,9,2,3] [] [] t132132 = true := by
  dsimp only [t132132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167744_ok,t167745_ok,t167746_ok,t167747_ok]
  decide +kernel
def t132131 : CertTree := (.conflictDup 6 8 8 10)
theorem t132131_ok : checkTreeNode 12 85 12 [1,0,7,8,0,6,4,9,11,2,3] [] [] t132131 = true := by
  decide +kernel
def t132130 : CertTree := (.conflictDup 3 5 5 8)
theorem t132130_ok : checkTreeNode 12 85 12 [1,0,7,8,11,6,4,9,0,2,3] [] [] t132130 = true := by
  decide +kernel
def t132129 : CertTree := (.conflictDup 0 3 5 8)
theorem t132129_ok : checkTreeNode 12 85 12 [1,11,7,8,0,6,4,9,0,2,3] [] [] t132129 = true := by
  decide +kernel
def t132128 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t132128_ok : checkTreeNode 12 85 12 [1,0,7,8,0,6,4,9,0,2,3] [11] [] t132128 = true := by
  decide +kernel
def t132127 : CertTree := (.conflictDup 0 3 8 11)
theorem t132127_ok : checkTreeNode 12 85 12 [1,8,7,0,0,6,4,0,11,2,3] [] [] t132127 = true := by
  decide +kernel
def t132126 : CertTree := (.conflictDup 1 3 6 8)
theorem t132126_ok : checkTreeNode 12 85 12 [1,8,7,0,0,6,4,11,0,2,3] [] [] t132126 = true := by
  decide +kernel
def t132125 : CertTree := (.branch false t167740 [(3,t167741),(7,t167742),(8,t167743)])
theorem t132125_ok : checkTreeNode 12 85 12 [1,8,7,0,11,6,4,0,0,2,3] [] [] t132125 = true := by
  dsimp only [t132125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167740_ok,t167741_ok,t167742_ok,t167743_ok]
  decide +kernel
def t132124 : CertTree := (.branch false t167736 [(4,t167737),(7,t167738),(8,t167739)])
theorem t132124_ok : checkTreeNode 12 85 12 [1,8,7,11,0,6,4,0,0,2,3] [] [] t132124 = true := by
  dsimp only [t132124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167736_ok,t167737_ok,t167738_ok,t167739_ok]
  decide +kernel
def t132123 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t132123_ok : checkTreeNode 12 85 12 [1,8,7,0,0,6,4,0,0,2,3] [11] [] t132123 = true := by
  decide +kernel
def t132122 : CertTree := (.conflictDup 6 8 8 10)
theorem t132122_ok : checkTreeNode 12 85 12 [1,7,0,0,0,6,4,9,11,2,3] [] [] t132122 = true := by
  decide +kernel
def t132121 : CertTree := (.branch false t167732 [(2,t167733),(3,t167734),(8,t167735)])
theorem t132121_ok : checkTreeNode 12 85 12 [1,7,0,0,11,6,4,9,0,2,3] [] [] t132121 = true := by
  dsimp only [t132121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167732_ok,t167733_ok,t167734_ok,t167735_ok]
  decide +kernel
def t132120 : CertTree := (.branch false t167728 [(2,t167729),(4,t167730),(8,t167731)])
theorem t132120_ok : checkTreeNode 12 85 12 [1,7,0,11,0,6,4,9,0,2,3] [] [] t132120 = true := by
  dsimp only [t132120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167728_ok,t167729_ok,t167730_ok,t167731_ok]
  decide +kernel
def t132119 : CertTree := (.conflictDup 0 3 5 8)
theorem t132119_ok : checkTreeNode 12 85 12 [1,7,11,0,0,6,4,9,0,2,3] [] [] t132119 = true := by
  decide +kernel
def t132118 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t132118_ok : checkTreeNode 12 85 12 [1,7,0,0,0,6,4,9,0,2,3] [11] [] t132118 = true := by
  decide +kernel
def t132117 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t132117_ok : checkTreeNode 12 85 12 [1,7,0,0,9,6,4,0,11,2,3] [] [] t132117 = true := by
  decide +kernel
def t132116 : CertTree := (.conflictDup 4 6 6 8)
theorem t132116_ok : checkTreeNode 12 85 12 [1,7,0,0,9,6,4,11,0,2,3] [] [] t132116 = true := by
  decide +kernel
def t132115 : CertTree := (.branch false t167724 [(2,t167725),(7,t167726),(8,t167727)])
theorem t132115_ok : checkTreeNode 12 85 12 [1,7,0,11,9,6,4,0,0,2,3] [] [] t132115 = true := by
  dsimp only [t132115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167724_ok,t167725_ok,t167726_ok,t167727_ok]
  decide +kernel
def t132114 : CertTree := (.conflictDup 0 3 4 7)
theorem t132114_ok : checkTreeNode 12 85 12 [1,7,11,0,9,6,4,0,0,2,3] [] [] t132114 = true := by
  decide +kernel
def t132113 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t132113_ok : checkTreeNode 12 85 12 [1,7,0,0,9,6,4,0,0,2,3] [11] [] t132113 = true := by
  decide +kernel
def t132112 : CertTree := (.branch false t167720 [(2,t167721),(4,t167722),(7,t167723)])
theorem t132112_ok : checkTreeNode 12 85 12 [1,7,0,9,0,6,4,0,11,2,3] [] [] t132112 = true := by
  dsimp only [t132112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167720_ok,t167721_ok,t167722_ok,t167723_ok]
  decide +kernel
def t132111 : CertTree := (.branch false t167716 [(2,t167717),(4,t167718),(8,t167719)])
theorem t132111_ok : checkTreeNode 12 85 12 [1,7,0,9,0,6,4,11,0,2,3] [] [] t132111 = true := by
  dsimp only [t132111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167716_ok,t167717_ok,t167718_ok,t167719_ok]
  decide +kernel
def t132110 : CertTree := (.branch false t167712 [(2,t167713),(7,t167714),(8,t167715)])
theorem t132110_ok : checkTreeNode 12 85 12 [1,7,0,9,11,6,4,0,0,2,3] [] [] t132110 = true := by
  dsimp only [t132110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167712_ok,t167713_ok,t167714_ok,t167715_ok]
  decide +kernel
def t132109 : CertTree := (.branch false t167708 [(4,t167709),(7,t167710),(8,t167711)])
theorem t132109_ok : checkTreeNode 12 85 12 [1,7,11,9,0,6,4,0,0,2,3] [] [] t132109 = true := by
  dsimp only [t132109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167708_ok,t167709_ok,t167710_ok,t167711_ok]
  decide +kernel
def t132108 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t132108_ok : checkTreeNode 12 85 12 [1,7,0,9,0,6,4,0,0,2,3] [11] [] t132108 = true := by
  decide +kernel
def t132107 : CertTree := (.conflictDup 1 3 8 11)
theorem t132107_ok : checkTreeNode 12 85 12 [1,7,9,0,0,6,4,0,11,2,3] [] [] t132107 = true := by
  decide +kernel
def t132106 : CertTree := (.branch false t167704 [(3,t167705),(4,t167706),(8,t167707)])
theorem t132106_ok : checkTreeNode 12 85 12 [1,7,9,0,0,6,4,11,0,2,3] [] [] t132106 = true := by
  dsimp only [t132106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167704_ok,t167705_ok,t167706_ok,t167707_ok]
  decide +kernel
def t132105 : CertTree := (.conflictDup 0 3 4 6)
theorem t132105_ok : checkTreeNode 12 85 12 [1,7,9,0,11,6,4,0,0,2,3] [] [] t132105 = true := by
  decide +kernel
def t132104 : CertTree := (.branch false t167700 [(4,t167701),(7,t167702),(8,t167703)])
theorem t132104_ok : checkTreeNode 12 85 12 [1,7,9,11,0,6,4,0,0,2,3] [] [] t132104 = true := by
  dsimp only [t132104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167700_ok,t167701_ok,t167702_ok,t167703_ok]
  decide +kernel
def t132103 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t132103_ok : checkTreeNode 12 85 12 [1,7,9,0,0,6,4,0,0,2,3] [11] [] t132103 = true := by
  decide +kernel
def t93851 : CertTree := (.branch false t132151 [(2,t132152),(3,t132153),(7,t132154),(8,t132155)])
theorem t93851_ok : checkTreeNode 12 85 11 [1,8,0,0,7,6,4,0,0,2,3] [] [] t93851 = true := by
  dsimp only [t93851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132151_ok,t132152_ok,t132153_ok,t132154_ok,t132155_ok]
  decide +kernel
def t93850 : CertTree := (.advance 8 10 t132150)
theorem t93850_ok : checkTreeNode 12 85 11 [1,0,8,7,0,6,4,0,9,2,3] [] [] t93850 = true := by
  dsimp only [t93850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132150_ok]
  decide +kernel
def t93849 : CertTree := (.branch false t132146 [(1,t132147),(4,t132148),(8,t132149)])
theorem t93849_ok : checkTreeNode 12 85 11 [1,0,8,7,0,6,4,9,0,2,3] [] [] t93849 = true := by
  dsimp only [t93849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132146_ok,t132147_ok,t132148_ok,t132149_ok]
  decide +kernel
def t93848 : CertTree := (.branch false t132141 [(2,t132142),(4,t132143),(7,t132144),(8,t132145)])
theorem t93848_ok : checkTreeNode 12 85 11 [1,8,0,7,0,6,4,0,0,2,3] [] [] t93848 = true := by
  dsimp only [t93848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132141_ok,t132142_ok,t132143_ok,t132144_ok,t132145_ok]
  decide +kernel
def t93847 : CertTree := (.branch false t132137 [(1,t132138),(4,t132139),(8,t132140)])
theorem t93847_ok : checkTreeNode 12 85 11 [1,0,7,9,0,6,4,8,0,2,3] [] [] t93847 = true := by
  dsimp only [t93847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132137_ok,t132138_ok,t132139_ok,t132140_ok]
  decide +kernel
def t93846 : CertTree := (.branch false t132133 [(1,t132134),(3,t132135),(8,t132136)])
theorem t93846_ok : checkTreeNode 12 85 11 [1,0,7,0,8,6,4,9,0,2,3] [] [] t93846 = true := by
  dsimp only [t93846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132133_ok,t132134_ok,t132135_ok,t132136_ok]
  decide +kernel
def t93845 : CertTree := (.advance 8 10 t132132)
theorem t93845_ok : checkTreeNode 12 85 11 [1,0,7,8,0,6,4,0,9,2,3] [] [] t93845 = true := by
  dsimp only [t93845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132132_ok]
  decide +kernel
def t93844 : CertTree := (.branch false t132128 [(1,t132129),(4,t132130),(8,t132131)])
theorem t93844_ok : checkTreeNode 12 85 11 [1,0,7,8,0,6,4,9,0,2,3] [] [] t93844 = true := by
  dsimp only [t93844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132128_ok,t132129_ok,t132130_ok,t132131_ok]
  decide +kernel
def t93843 : CertTree := (.branch false t132123 [(3,t132124),(4,t132125),(7,t132126),(8,t132127)])
theorem t93843_ok : checkTreeNode 12 85 11 [1,8,7,0,0,6,4,0,0,2,3] [] [] t93843 = true := by
  dsimp only [t93843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132123_ok,t132124_ok,t132125_ok,t132126_ok,t132127_ok]
  decide +kernel
def t93842 : CertTree := (.branch false t132118 [(2,t132119),(3,t132120),(4,t132121),(8,t132122)])
theorem t93842_ok : checkTreeNode 12 85 11 [1,7,0,0,0,6,4,9,0,2,3] [] [] t93842 = true := by
  dsimp only [t93842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132118_ok,t132119_ok,t132120_ok,t132121_ok,t132122_ok]
  decide +kernel
def t93841 : CertTree := (.branch false t132113 [(2,t132114),(3,t132115),(7,t132116),(8,t132117)])
theorem t93841_ok : checkTreeNode 12 85 11 [1,7,0,0,9,6,4,0,0,2,3] [] [] t93841 = true := by
  dsimp only [t93841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132113_ok,t132114_ok,t132115_ok,t132116_ok,t132117_ok]
  decide +kernel
def t93840 : CertTree := (.branch false t132108 [(2,t132109),(4,t132110),(7,t132111),(8,t132112)])
theorem t93840_ok : checkTreeNode 12 85 11 [1,7,0,9,0,6,4,0,0,2,3] [] [] t93840 = true := by
  dsimp only [t93840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132108_ok,t132109_ok,t132110_ok,t132111_ok,t132112_ok]
  decide +kernel
def t93839 : CertTree := (.branch false t132103 [(3,t132104),(4,t132105),(7,t132106),(8,t132107)])
theorem t93839_ok : checkTreeNode 12 85 11 [1,7,9,0,0,6,4,0,0,2,3] [] [] t93839 = true := by
  dsimp only [t93839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132103_ok,t132104_ok,t132105_ok,t132106_ok,t132107_ok]
  decide +kernel
def t57097 : CertTree := (.dual 10005 [(556,p 0xb96838b4186922082),(1111,p 0x842048a1082),(2222,p 0x842038a1082)] [])
theorem t57097_ok : checkTreeNode 12 85 10 [1,0,0,8,7,6,4,0,9,2,3] [] [] t57097 = true := by
  decide +kernel
def t57096 : CertTree := (.conflictDup 4 6 6 8)
theorem t57096_ok : checkTreeNode 12 85 10 [1,0,0,8,7,6,4,9,0,2,3] [] [] t57096 = true := by
  decide +kernel
def t57095 : CertTree := (.conflictDup 2 4 4 7)
theorem t57095_ok : checkTreeNode 12 85 10 [1,0,9,8,7,6,4,0,0,2,3] [] [] t57095 = true := by
  decide +kernel
def t57094 : CertTree := (.conflictDup 0 2 5 7)
theorem t57094_ok : checkTreeNode 12 85 10 [1,9,0,8,7,6,4,0,0,2,3] [] [] t57094 = true := by
  decide +kernel
def t57093 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t57093_ok : checkTreeNode 12 85 10 [1,0,0,8,7,6,4,0,0,2,3] [9] [] t57093 = true := by
  decide +kernel
def t57092 : CertTree := (.dual 10005 [(417,p 0x2e5a0e2d061682911c831a3082),(277,p 0x10840d10830a1082),(2639,p 0x421010840a1082)] [])
theorem t57092_ok : checkTreeNode 12 85 10 [1,0,8,0,7,6,4,0,9,2,3] [] [] t57092 = true := by
  decide +kernel
def t57091 : CertTree := (.conflictDup 4 6 6 8)
theorem t57091_ok : checkTreeNode 12 85 10 [1,0,8,0,7,6,4,9,0,2,3] [] [] t57091 = true := by
  decide +kernel
def t57090 : CertTree := (.conflictDup 2 4 4 7)
theorem t57090_ok : checkTreeNode 12 85 10 [1,0,8,9,7,6,4,0,0,2,3] [] [] t57090 = true := by
  decide +kernel
def t57089 : CertTree := (.conflictDup 0 2 5 7)
theorem t57089_ok : checkTreeNode 12 85 10 [1,9,8,0,7,6,4,0,0,2,3] [] [] t57089 = true := by
  decide +kernel
def t57088 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t57088_ok : checkTreeNode 12 85 10 [1,0,8,0,7,6,4,0,0,2,3] [9] [] t57088 = true := by
  decide +kernel
def t57087 : CertTree := (.advance 5 7 t93851)
theorem t57087_ok : checkTreeNode 12 85 10 [1,8,0,0,7,6,4,0,0,2,3] [] [] t57087 = true := by
  dsimp only [t57087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93851_ok]
  decide +kernel
def t57086 : CertTree := (.conflictDup 4 6 8 11)
theorem t57086_ok : checkTreeNode 12 85 10 [1,0,0,7,8,6,4,0,9,2,3] [] [] t57086 = true := by
  decide +kernel
def t57085 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t57085_ok : checkTreeNode 12 85 10 [1,0,0,7,8,6,4,9,0,2,3] [] [] t57085 = true := by
  decide +kernel
def t57084 : CertTree := (.dual 10000 [(714,p 0x175cb41c4a0c2105162882),(238,p 0xba2420e2106122082),(715,p 0x5d121070e1882)] [])
theorem t57084_ok : checkTreeNode 12 85 10 [1,0,9,7,8,6,4,0,0,2,3] [] [] t57084 = true := by
  decide +kernel
def t57083 : CertTree := (.conflictDup 0 2 5 7)
theorem t57083_ok : checkTreeNode 12 85 10 [1,9,0,7,8,6,4,0,0,2,3] [] [] t57083 = true := by
  decide +kernel
def t57082 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t57082_ok : checkTreeNode 12 85 10 [1,0,0,7,8,6,4,0,0,2,3] [9] [] t57082 = true := by
  decide +kernel
def t57081 : CertTree := (.advance 5 7 t93850)
theorem t57081_ok : checkTreeNode 12 85 10 [1,0,8,7,0,6,4,0,9,2,3] [] [] t57081 = true := by
  dsimp only [t57081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93850_ok]
  decide +kernel
def t57080 : CertTree := (.advance 5 7 t93849)
theorem t57080_ok : checkTreeNode 12 85 10 [1,0,8,7,0,6,4,9,0,2,3] [] [] t57080 = true := by
  dsimp only [t57080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93849_ok]
  decide +kernel
def t57079 : CertTree := (.conflictDup 2 4 4 6)
theorem t57079_ok : checkTreeNode 12 85 10 [1,0,8,7,9,6,4,0,0,2,3] [] [] t57079 = true := by
  decide +kernel
def t57078 : CertTree := (.conflictDup 0 2 5 7)
theorem t57078_ok : checkTreeNode 12 85 10 [1,9,8,7,0,6,4,0,0,2,3] [] [] t57078 = true := by
  decide +kernel
def t57077 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t57077_ok : checkTreeNode 12 85 10 [1,0,8,7,0,6,4,0,0,2,3] [9] [] t57077 = true := by
  decide +kernel
def t57076 : CertTree := (.advance 5 7 t93848)
theorem t57076_ok : checkTreeNode 12 85 10 [1,8,0,7,0,6,4,0,0,2,3] [] [] t57076 = true := by
  dsimp only [t57076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93848_ok]
  decide +kernel
def t57075 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t57075_ok : checkTreeNode 12 85 10 [1,0,7,0,0,6,4,8,9,2,3] [] [] t57075 = true := by
  decide +kernel
def t57074 : CertTree := (.dual 9998 [(769,p 0x5cb4a05a4e2d261292911c83162882),(1923,p 0xa1082)] [])
theorem t57074_ok : checkTreeNode 12 85 10 [1,0,7,0,9,6,4,8,0,2,3] [] [] t57074 = true := by
  decide +kernel
def t57073 : CertTree := (.advance 5 7 t93847)
theorem t57073_ok : checkTreeNode 12 85 10 [1,0,7,9,0,6,4,8,0,2,3] [] [] t57073 = true := by
  dsimp only [t57073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93847_ok]
  decide +kernel
def t57072 : CertTree := (.conflictDup 0 2 5 7)
theorem t57072_ok : checkTreeNode 12 85 10 [1,9,7,0,0,6,4,8,0,2,3] [] [] t57072 = true := by
  decide +kernel
def t57071 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t57071_ok : checkTreeNode 12 85 10 [1,0,7,0,0,6,4,8,0,2,3] [9] [] t57071 = true := by
  decide +kernel
def t57070 : CertTree := (.conflictDup 4 6 8 11)
theorem t57070_ok : checkTreeNode 12 85 10 [1,0,7,0,8,6,4,0,9,2,3] [] [] t57070 = true := by
  decide +kernel
def t57069 : CertTree := (.advance 5 7 t93846)
theorem t57069_ok : checkTreeNode 12 85 10 [1,0,7,0,8,6,4,9,0,2,3] [] [] t57069 = true := by
  dsimp only [t57069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93846_ok]
  decide +kernel
def t57068 : CertTree := (.dual 10000 [(714,p 0x175cb41c4a0c2105162882),(238,p 0xba2420e2106122082),(715,p 0x5d121070e1882)] [])
theorem t57068_ok : checkTreeNode 12 85 10 [1,0,7,9,8,6,4,0,0,2,3] [] [] t57068 = true := by
  decide +kernel
def t57067 : CertTree := (.conflictDup 0 2 5 7)
theorem t57067_ok : checkTreeNode 12 85 10 [1,9,7,0,8,6,4,0,0,2,3] [] [] t57067 = true := by
  decide +kernel
def t57066 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t57066_ok : checkTreeNode 12 85 10 [1,0,7,0,8,6,4,0,0,2,3] [9] [] t57066 = true := by
  decide +kernel
def t57065 : CertTree := (.advance 5 7 t93845)
theorem t57065_ok : checkTreeNode 12 85 10 [1,0,7,8,0,6,4,0,9,2,3] [] [] t57065 = true := by
  dsimp only [t57065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93845_ok]
  decide +kernel
def t57064 : CertTree := (.advance 5 7 t93844)
theorem t57064_ok : checkTreeNode 12 85 10 [1,0,7,8,0,6,4,9,0,2,3] [] [] t57064 = true := by
  dsimp only [t57064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93844_ok]
  decide +kernel
def t57063 : CertTree := (.conflictDup 2 4 4 6)
theorem t57063_ok : checkTreeNode 12 85 10 [1,0,7,8,9,6,4,0,0,2,3] [] [] t57063 = true := by
  decide +kernel
def t57062 : CertTree := (.conflictDup 0 2 5 7)
theorem t57062_ok : checkTreeNode 12 85 10 [1,9,7,8,0,6,4,0,0,2,3] [] [] t57062 = true := by
  decide +kernel
def t57061 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t57061_ok : checkTreeNode 12 85 10 [1,0,7,8,0,6,4,0,0,2,3] [9] [] t57061 = true := by
  decide +kernel
def t57060 : CertTree := (.advance 5 7 t93843)
theorem t57060_ok : checkTreeNode 12 85 10 [1,8,7,0,0,6,4,0,0,2,3] [] [] t57060 = true := by
  dsimp only [t57060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93843_ok]
  decide +kernel
def t57059 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t57059_ok : checkTreeNode 12 85 10 [1,7,0,0,0,6,4,0,9,2,3] [] [] t57059 = true := by
  decide +kernel
def t57058 : CertTree := (.advance 5 7 t93842)
theorem t57058_ok : checkTreeNode 12 85 10 [1,7,0,0,0,6,4,9,0,2,3] [] [] t57058 = true := by
  dsimp only [t57058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93842_ok]
  decide +kernel
def t57057 : CertTree := (.advance 5 7 t93841)
theorem t57057_ok : checkTreeNode 12 85 10 [1,7,0,0,9,6,4,0,0,2,3] [] [] t57057 = true := by
  dsimp only [t57057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93841_ok]
  decide +kernel
def t57056 : CertTree := (.advance 5 7 t93840)
theorem t57056_ok : checkTreeNode 12 85 10 [1,7,0,9,0,6,4,0,0,2,3] [] [] t57056 = true := by
  dsimp only [t57056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93840_ok]
  decide +kernel
def t57055 : CertTree := (.advance 5 7 t93839)
theorem t57055_ok : checkTreeNode 12 85 10 [1,7,9,0,0,6,4,0,0,2,3] [] [] t57055 = true := by
  dsimp only [t57055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93839_ok]
  decide +kernel
def t57054 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t57054_ok : checkTreeNode 12 85 10 [1,7,0,0,0,6,4,0,0,2,3] [9] [] t57054 = true := by
  decide +kernel
def t30490 : CertTree := (.conflictDup 4 6 8 11)
theorem t30490_ok : checkTreeNode 12 85 9 [1,0,0,0,7,6,4,0,8,2,3] [] [] t30490 = true := by
  decide +kernel
def t30489 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d25227962882),(1333,p 0x1238a1082),(1000,p 0x38a1082)] [])
theorem t30489_ok : checkTreeNode 12 85 9 [1,0,0,0,7,6,4,8,0,2,3] [] [] t30489 = true := by
  decide +kernel
def t30488 : CertTree := (.branch false t57093 [(1,t57094),(2,t57095),(7,t57096),(8,t57097)])
theorem t30488_ok : checkTreeNode 12 85 9 [1,0,0,8,7,6,4,0,0,2,3] [] [] t30488 = true := by
  dsimp only [t30488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57093_ok,t57094_ok,t57095_ok,t57096_ok,t57097_ok]
  decide +kernel
def t30487 : CertTree := (.branch false t57088 [(1,t57089),(3,t57090),(7,t57091),(8,t57092)])
theorem t30487_ok : checkTreeNode 12 85 9 [1,0,8,0,7,6,4,0,0,2,3] [] [] t30487 = true := by
  dsimp only [t30487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57088_ok,t57089_ok,t57090_ok,t57091_ok,t57092_ok]
  decide +kernel
def t30486 : CertTree := (.advance 0 2 t57087)
theorem t30486_ok : checkTreeNode 12 85 9 [1,8,0,0,7,6,4,0,0,2,3] [] [] t30486 = true := by
  dsimp only [t30486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57087_ok]
  decide +kernel
def t30485 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t30485_ok : checkTreeNode 12 85 9 [1,0,0,0,7,6,4,0,0,2,3] [8] [] t30485 = true := by
  decide +kernel
def t30484 : CertTree := (.conflictDup 5 7 8 10)
theorem t30484_ok : checkTreeNode 12 85 9 [1,0,0,7,0,6,4,0,8,2,3] [] [] t30484 = true := by
  decide +kernel
def t30483 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t30483_ok : checkTreeNode 12 85 9 [1,0,0,7,0,6,4,8,0,2,3] [] [] t30483 = true := by
  decide +kernel
def t30482 : CertTree := (.branch false t57082 [(1,t57083),(2,t57084),(7,t57085),(8,t57086)])
theorem t30482_ok : checkTreeNode 12 85 9 [1,0,0,7,8,6,4,0,0,2,3] [] [] t30482 = true := by
  dsimp only [t30482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57082_ok,t57083_ok,t57084_ok,t57085_ok,t57086_ok]
  decide +kernel
def t30481 : CertTree := (.branch false t57077 [(1,t57078),(4,t57079),(7,t57080),(8,t57081)])
theorem t30481_ok : checkTreeNode 12 85 9 [1,0,8,7,0,6,4,0,0,2,3] [] [] t30481 = true := by
  dsimp only [t30481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57077_ok,t57078_ok,t57079_ok,t57080_ok,t57081_ok]
  decide +kernel
def t30480 : CertTree := (.advance 0 2 t57076)
theorem t30480_ok : checkTreeNode 12 85 9 [1,8,0,7,0,6,4,0,0,2,3] [] [] t30480 = true := by
  dsimp only [t30480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57076_ok]
  decide +kernel
def t30479 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t30479_ok : checkTreeNode 12 85 9 [1,0,0,7,0,6,4,0,0,2,3] [8] [] t30479 = true := by
  decide +kernel
def t30478 : CertTree := (.conflictDup 5 7 8 10)
theorem t30478_ok : checkTreeNode 12 85 9 [1,0,7,0,0,6,4,0,8,2,3] [] [] t30478 = true := by
  decide +kernel
def t30477 : CertTree := (.branch false t57071 [(1,t57072),(3,t57073),(4,t57074),(8,t57075)])
theorem t30477_ok : checkTreeNode 12 85 9 [1,0,7,0,0,6,4,8,0,2,3] [] [] t30477 = true := by
  dsimp only [t30477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57071_ok,t57072_ok,t57073_ok,t57074_ok,t57075_ok]
  decide +kernel
def t30476 : CertTree := (.branch false t57066 [(1,t57067),(3,t57068),(7,t57069),(8,t57070)])
theorem t30476_ok : checkTreeNode 12 85 9 [1,0,7,0,8,6,4,0,0,2,3] [] [] t30476 = true := by
  dsimp only [t30476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57066_ok,t57067_ok,t57068_ok,t57069_ok,t57070_ok]
  decide +kernel
def t30475 : CertTree := (.branch false t57061 [(1,t57062),(4,t57063),(7,t57064),(8,t57065)])
theorem t30475_ok : checkTreeNode 12 85 9 [1,0,7,8,0,6,4,0,0,2,3] [] [] t30475 = true := by
  dsimp only [t30475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57061_ok,t57062_ok,t57063_ok,t57064_ok,t57065_ok]
  decide +kernel
def t30474 : CertTree := (.advance 0 2 t57060)
theorem t30474_ok : checkTreeNode 12 85 9 [1,8,7,0,0,6,4,0,0,2,3] [] [] t30474 = true := by
  dsimp only [t30474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57060_ok]
  decide +kernel
def t30473 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t30473_ok : checkTreeNode 12 85 9 [1,0,7,0,0,6,4,0,0,2,3] [8] [] t30473 = true := by
  decide +kernel
def t30472 : CertTree := (.branch false t57054 [(2,t57055),(3,t57056),(4,t57057),(7,t57058),(8,t57059)])
theorem t30472_ok : checkTreeNode 12 85 9 [1,7,0,0,0,6,4,0,0,2,3] [] [] t30472 = true := by
  dsimp only [t30472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57054_ok,t57055_ok,t57056_ok,t57057_ok,t57058_ok,t57059_ok]
  decide +kernel
def t15363 : CertTree := (.dual 9998 [(833,p 0xb96838b41879e6922082),(834,p 0x69238a1082),(1666,p 0x59238a1082)] [])
theorem t15363_ok : checkTreeNode 12 85 8 [1,0,0,0,0,6,4,0,7,2,3] [] [] t15363 = true := by
  decide +kernel
def t15362 : CertTree := (.dual 10000 [(455,p 0x172d2816938a49889e6922082),(454,p 0x172d2816938a49889e5922082),(2273,p 0x59238a1082)] [])
theorem t15362_ok : checkTreeNode 12 85 8 [1,0,0,0,0,6,4,7,0,2,3] [] [] t15362 = true := by
  decide +kernel
def t15361 : CertTree := (.branch false t30485 [(1,t30486),(2,t30487),(3,t30488),(7,t30489),(8,t30490)])
theorem t15361_ok : checkTreeNode 12 85 8 [1,0,0,0,7,6,4,0,0,2,3] [] [] t15361 = true := by
  dsimp only [t15361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30485_ok,t30486_ok,t30487_ok,t30488_ok,t30489_ok,t30490_ok]
  decide +kernel
def t15360 : CertTree := (.branch false t30479 [(1,t30480),(2,t30481),(4,t30482),(7,t30483),(8,t30484)])
theorem t15360_ok : checkTreeNode 12 85 8 [1,0,0,7,0,6,4,0,0,2,3] [] [] t15360 = true := by
  dsimp only [t15360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30479_ok,t30480_ok,t30481_ok,t30482_ok,t30483_ok,t30484_ok]
  decide +kernel
def t15359 : CertTree := (.branch false t30473 [(1,t30474),(3,t30475),(4,t30476),(7,t30477),(8,t30478)])
theorem t15359_ok : checkTreeNode 12 85 8 [1,0,7,0,0,6,4,0,0,2,3] [] [] t15359 = true := by
  dsimp only [t15359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30473_ok,t30474_ok,t30475_ok,t30476_ok,t30477_ok,t30478_ok]
  decide +kernel
def t15358 : CertTree := (.advance 0 2 t30472)
theorem t15358_ok : checkTreeNode 12 85 8 [1,7,0,0,0,6,4,0,0,2,3] [] [] t15358 = true := by
  dsimp only [t15358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30472_ok]
  decide +kernel
def t15357 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e6962882),(1,p 0x2eb92838841879a5922082),(2,p 0x2eb90838841879a4922082),(3,p 0x1744841c69638e1882),(1,p 0x10840b10840a1082)] [])
theorem t15357_ok : checkTreeNode 12 85 8 [1,0,0,0,0,6,4,0,0,2,3] [7] [] t15357 = true := by
  decide +kernel
def t7182 : CertTree := (.branch false t15357 [(1,t15358),(2,t15359),(3,t15360),(4,t15361),(7,t15362),(8,t15363)])
theorem t7182_ok : checkTreeNode 12 85 7 [1,0,0,0,0,6,4,0,0,2,3] [] [] t7182 = true := by
  dsimp only [t7182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15357_ok,t15358_ok,t15359_ok,t15360_ok,t15361_ok,t15362_ok,t15363_ok]
  decide +kernel
end Pure12L85
