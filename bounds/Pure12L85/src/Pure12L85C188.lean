import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202438 : CertTree := (.conflictDup 6 8 8 11)
theorem t202438_ok : checkTreeNode 12 85 15 [1,5,0,4,9,2,14,8,12,7,3] [] [] t202438 = true := by
  decide +kernel
def t202437 : CertTree := (.conflictDup 1 3 8 10)
theorem t202437_ok : checkTreeNode 12 85 15 [1,5,14,4,9,2,0,8,12,7,3] [] [] t202437 = true := by
  decide +kernel
def t202436 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202436_ok : checkTreeNode 12 85 15 [1,5,0,4,9,2,0,8,12,7,3] [14] [] t202436 = true := by
  decide +kernel
def t188745 : CertTree := (.conflictDup 0 4 7 10)
theorem t188745_ok : checkTreeNode 12 85 14 [1,10,12,4,0,2,5,13,8,6,3] [] [] t188745 = true := by
  decide +kernel
def t188744 : CertTree := (.conflictDup 3 5 8 11)
theorem t188744_ok : checkTreeNode 12 85 14 [1,10,12,4,13,2,5,0,8,6,3] [] [] t188744 = true := by
  decide +kernel
def t188743 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188743_ok : checkTreeNode 12 85 14 [1,10,12,4,0,2,5,0,8,6,3] [13] [] t188743 = true := by
  decide +kernel
def t188742 : CertTree := (.conflictDup 4 6 8 10)
theorem t188742_ok : checkTreeNode 12 85 14 [1,5,0,4,13,2,9,12,8,7,3] [] [] t188742 = true := by
  decide +kernel
def t188741 : CertTree := (.conflictDup 1 3 8 11)
theorem t188741_ok : checkTreeNode 12 85 14 [1,5,13,4,0,2,9,12,8,7,3] [] [] t188741 = true := by
  decide +kernel
def t188740 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188740_ok : checkTreeNode 12 85 14 [1,5,0,4,0,2,9,12,8,7,3] [13] [] t188740 = true := by
  decide +kernel
def t188739 : CertTree := (.branch false t202436 [(2,t202437),(6,t202438)])
theorem t188739_ok : checkTreeNode 12 85 14 [1,5,0,4,9,2,0,8,12,7,3] [] [] t188739 = true := by
  dsimp only [t188739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202436_ok,t202437_ok,t202438_ok]
  decide +kernel
def t188738 : CertTree := (.conflictDup 4 7 7 9)
theorem t188738_ok : checkTreeNode 12 85 14 [1,5,0,4,13,2,7,10,12,8,3] [] [] t188738 = true := by
  decide +kernel
def t188737 : CertTree := (.conflictDup 0 4 8 11)
theorem t188737_ok : checkTreeNode 12 85 14 [1,5,13,4,0,2,7,10,12,8,3] [] [] t188737 = true := by
  decide +kernel
def t188736 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188736_ok : checkTreeNode 12 85 14 [1,5,0,4,0,2,7,10,12,8,3] [13] [] t188736 = true := by
  decide +kernel
def t161956 : CertTree := (.conflictDup 6 8 8 11)
theorem t161956_ok : checkTreeNode 12 85 13 [1,10,0,4,0,2,5,12,8,6,3] [] [] t161956 = true := by
  decide +kernel
def t161955 : CertTree := (.conflictDup 4 6 8 10)
theorem t161955_ok : checkTreeNode 12 85 13 [1,10,0,4,12,2,5,0,8,6,3] [] [] t161955 = true := by
  decide +kernel
def t161954 : CertTree := (.branch false t188743 [(4,t188744),(7,t188745)])
theorem t161954_ok : checkTreeNode 12 85 13 [1,10,12,4,0,2,5,0,8,6,3] [] [] t161954 = true := by
  dsimp only [t161954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188743_ok,t188744_ok,t188745_ok]
  decide +kernel
def t161953 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161953_ok : checkTreeNode 12 85 13 [1,10,0,4,0,2,5,0,8,6,3] [12] [] t161953 = true := by
  decide +kernel
def t161952 : CertTree := (.branch false t188740 [(2,t188741),(4,t188742)])
theorem t161952_ok : checkTreeNode 12 85 13 [1,5,0,4,0,2,9,12,8,7,3] [] [] t161952 = true := by
  dsimp only [t161952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188740_ok,t188741_ok,t188742_ok]
  decide +kernel
def t161951 : CertTree := (.conflictDup 3 6 8 11)
theorem t161951_ok : checkTreeNode 12 85 13 [1,5,0,4,12,2,9,0,8,7,3] [] [] t161951 = true := by
  decide +kernel
def t161950 : CertTree := (.conflictDup 0 3 8 11)
theorem t161950_ok : checkTreeNode 12 85 13 [1,5,12,4,0,2,9,0,8,7,3] [] [] t161950 = true := by
  decide +kernel
def t161949 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161949_ok : checkTreeNode 12 85 13 [1,5,0,4,0,2,9,0,8,7,3] [12] [] t161949 = true := by
  decide +kernel
def t161948 : CertTree := (.conflictDup 5 8 8 10)
theorem t161948_ok : checkTreeNode 12 85 13 [1,5,0,4,0,2,9,8,12,7,3] [] [] t161948 = true := by
  decide +kernel
def t161947 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t161947_ok : checkTreeNode 12 85 13 [1,5,0,4,12,2,9,8,0,7,3] [] [] t161947 = true := by
  decide +kernel
def t161946 : CertTree := (.conflictDup 1 3 6 8)
theorem t161946_ok : checkTreeNode 12 85 13 [1,5,12,4,0,2,9,8,0,7,3] [] [] t161946 = true := by
  decide +kernel
def t161945 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161945_ok : checkTreeNode 12 85 13 [1,5,0,4,0,2,9,8,0,7,3] [12] [] t161945 = true := by
  decide +kernel
def t161944 : CertTree := (.advance 3 5 t188739)
theorem t161944_ok : checkTreeNode 12 85 13 [1,5,0,4,9,2,0,8,12,7,3] [] [] t161944 = true := by
  dsimp only [t161944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188739_ok]
  decide +kernel
def t161943 : CertTree := (.dual 10 [(1,p 0x5cb4a04a4e34518828c2),(3,p 0x4a52)] [])
theorem t161943_ok : checkTreeNode 12 85 13 [1,5,0,4,9,2,12,8,0,7,3] [] [] t161943 = true := by
  decide +kernel
def t161942 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t161942_ok : checkTreeNode 12 85 13 [1,5,12,4,9,2,0,8,0,7,3] [] [] t161942 = true := by
  decide +kernel
def t161941 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161941_ok : checkTreeNode 12 85 13 [1,5,0,4,9,2,0,8,0,7,3] [12] [] t161941 = true := by
  decide +kernel
def t161940 : CertTree := (.conflictDup 5 8 8 11)
theorem t161940_ok : checkTreeNode 12 85 13 [1,5,0,4,0,2,7,12,10,8,3] [] [] t161940 = true := by
  decide +kernel
def t161939 : CertTree := (.conflictDup 4 7 8 11)
theorem t161939_ok : checkTreeNode 12 85 13 [1,5,0,4,12,2,7,0,10,8,3] [] [] t161939 = true := by
  decide +kernel
def t161938 : CertTree := (.conflictDup 1 4 8 11)
theorem t161938_ok : checkTreeNode 12 85 13 [1,5,12,4,0,2,7,0,10,8,3] [] [] t161938 = true := by
  decide +kernel
def t161937 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161937_ok : checkTreeNode 12 85 13 [1,5,0,4,0,2,7,0,10,8,3] [12] [] t161937 = true := by
  decide +kernel
def t161936 : CertTree := (.branch false t188736 [(2,t188737),(4,t188738)])
theorem t161936_ok : checkTreeNode 12 85 13 [1,5,0,4,0,2,7,10,12,8,3] [] [] t161936 = true := by
  dsimp only [t161936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188736_ok,t188737_ok,t188738_ok]
  decide +kernel
def t161935 : CertTree := (.dual 9997 [(714,p 0x172d2816938a4984a4a3c718830c2),(1429,p 0x4a52)] [])
theorem t161935_ok : checkTreeNode 12 85 13 [1,5,0,4,12,2,7,10,0,8,3] [] [] t161935 = true := by
  decide +kernel
def t161934 : CertTree := (.conflictDup 1 3 6 8)
theorem t161934_ok : checkTreeNode 12 85 13 [1,5,12,4,0,2,7,10,0,8,3] [] [] t161934 = true := by
  decide +kernel
def t161933 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161933_ok : checkTreeNode 12 85 13 [1,5,0,4,0,2,7,10,0,8,3] [12] [] t161933 = true := by
  decide +kernel
def t123917 : CertTree := (.conflictDup 6 8 8 10)
theorem t123917_ok : checkTreeNode 12 85 12 [1,7,0,4,0,2,11,5,10,6,3] [] [] t123917 = true := by
  decide +kernel
def t123916 : CertTree := (.conflictDup 3 5 7 9)
theorem t123916_ok : checkTreeNode 12 85 12 [1,7,0,4,11,2,0,5,10,6,3] [] [] t123916 = true := by
  decide +kernel
def t123915 : CertTree := (.conflictDup 0 3 8 11)
theorem t123915_ok : checkTreeNode 12 85 12 [1,7,11,4,0,2,0,5,10,6,3] [] [] t123915 = true := by
  decide +kernel
def t123914 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123914_ok : checkTreeNode 12 85 12 [1,7,0,4,0,2,0,5,10,6,3] [11] [] t123914 = true := by
  decide +kernel
def t123913 : CertTree := (.conflictDup 5 8 8 10)
theorem t123913_ok : checkTreeNode 12 85 12 [1,7,0,4,0,2,10,5,11,6,3] [] [] t123913 = true := by
  decide +kernel
def t123912 : CertTree := (.conflictDup 3 5 6 8)
theorem t123912_ok : checkTreeNode 12 85 12 [1,7,0,4,11,2,10,5,0,6,3] [] [] t123912 = true := by
  decide +kernel
def t123911 : CertTree := (.conflictDup 2 4 6 8)
theorem t123911_ok : checkTreeNode 12 85 12 [1,7,11,4,0,2,10,5,0,6,3] [] [] t123911 = true := by
  decide +kernel
def t123910 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123910_ok : checkTreeNode 12 85 12 [1,7,0,4,0,2,10,5,0,6,3] [11] [] t123910 = true := by
  decide +kernel
def t123909 : CertTree := (.conflictDup 3 6 7 9)
theorem t123909_ok : checkTreeNode 12 85 12 [1,7,0,4,10,2,0,5,11,6,3] [] [] t123909 = true := by
  decide +kernel
def t123908 : CertTree := (.conflictDup 3 6 6 8)
theorem t123908_ok : checkTreeNode 12 85 12 [1,7,0,4,10,2,11,5,0,6,3] [] [] t123908 = true := by
  decide +kernel
def t123907 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t123907_ok : checkTreeNode 12 85 12 [1,7,11,4,10,2,0,5,0,6,3] [] [] t123907 = true := by
  decide +kernel
def t123906 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123906_ok : checkTreeNode 12 85 12 [1,7,0,4,10,2,0,5,0,6,3] [11] [] t123906 = true := by
  decide +kernel
def t123905 : CertTree := (.branch false t161953 [(2,t161954),(4,t161955),(7,t161956)])
theorem t123905_ok : checkTreeNode 12 85 12 [1,10,0,4,0,2,5,0,8,6,3] [] [] t123905 = true := by
  dsimp only [t123905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161953_ok,t161954_ok,t161955_ok,t161956_ok]
  decide +kernel
def t123904 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t123904_ok : checkTreeNode 12 85 12 [1,5,0,4,0,2,11,9,8,7,3] [] [] t123904 = true := by
  decide +kernel
def t123903 : CertTree := (.conflictDup 3 5 8 10)
theorem t123903_ok : checkTreeNode 12 85 12 [1,5,0,4,11,2,0,9,8,7,3] [] [] t123903 = true := by
  decide +kernel
def t123902 : CertTree := (.conflictDup 2 4 8 10)
theorem t123902_ok : checkTreeNode 12 85 12 [1,5,11,4,0,2,0,9,8,7,3] [] [] t123902 = true := by
  decide +kernel
def t123901 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123901_ok : checkTreeNode 12 85 12 [1,5,0,4,0,2,0,9,8,7,3] [11] [] t123901 = true := by
  decide +kernel
def t123900 : CertTree := (.branch false t161949 [(2,t161950),(4,t161951),(7,t161952)])
theorem t123900_ok : checkTreeNode 12 85 12 [1,5,0,4,0,2,9,0,8,7,3] [] [] t123900 = true := by
  dsimp only [t123900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161949_ok,t161950_ok,t161951_ok,t161952_ok]
  decide +kernel
def t123899 : CertTree := (.conflictDup 6 8 8 11)
theorem t123899_ok : checkTreeNode 12 85 12 [1,5,0,4,0,2,11,8,9,7,3] [] [] t123899 = true := by
  decide +kernel
def t123898 : CertTree := (.conflictDup 3 6 7 9)
theorem t123898_ok : checkTreeNode 12 85 12 [1,5,0,4,11,2,0,8,9,7,3] [] [] t123898 = true := by
  decide +kernel
def t123897 : CertTree := (.conflictDup 1 3 8 10)
theorem t123897_ok : checkTreeNode 12 85 12 [1,5,11,4,0,2,0,8,9,7,3] [] [] t123897 = true := by
  decide +kernel
def t123896 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123896_ok : checkTreeNode 12 85 12 [1,5,0,4,0,2,0,8,9,7,3] [11] [] t123896 = true := by
  decide +kernel
def t123895 : CertTree := (.branch false t161945 [(2,t161946),(4,t161947),(8,t161948)])
theorem t123895_ok : checkTreeNode 12 85 12 [1,5,0,4,0,2,9,8,0,7,3] [] [] t123895 = true := by
  dsimp only [t123895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161945_ok,t161946_ok,t161947_ok,t161948_ok]
  decide +kernel
def t123894 : CertTree := (.branch false t161941 [(2,t161942),(6,t161943),(8,t161944)])
theorem t123894_ok : checkTreeNode 12 85 12 [1,5,0,4,9,2,0,8,0,7,3] [] [] t123894 = true := by
  dsimp only [t123894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161941_ok,t161942_ok,t161943_ok,t161944_ok]
  decide +kernel
def t123893 : CertTree := (.conflictDup 6 8 8 11)
theorem t123893_ok : checkTreeNode 12 85 12 [1,5,0,4,0,2,8,11,7,9,3] [] [] t123893 = true := by
  decide +kernel
def t123892 : CertTree := (.dual 10004 [(556,p 0x172d071683094144a083c718838c2),(277,p 0x4c841c420c24418820c2)] [])
theorem t123892_ok : checkTreeNode 12 85 12 [1,5,0,4,11,2,8,0,7,9,3] [] [] t123892 = true := by
  decide +kernel
def t123891 : CertTree := (.conflictDup 1 3 8 10)
theorem t123891_ok : checkTreeNode 12 85 12 [1,5,11,4,0,2,8,0,7,9,3] [] [] t123891 = true := by
  decide +kernel
def t123890 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123890_ok : checkTreeNode 12 85 12 [1,5,0,4,0,2,8,0,7,9,3] [11] [] t123890 = true := by
  decide +kernel
def t123889 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t123889_ok : checkTreeNode 12 85 12 [1,5,0,4,0,2,8,7,11,9,3] [] [] t123889 = true := by
  decide +kernel
def t123888 : CertTree := (.conflictDup 3 5 6 8)
theorem t123888_ok : checkTreeNode 12 85 12 [1,5,0,4,11,2,8,7,0,9,3] [] [] t123888 = true := by
  decide +kernel
def t123887 : CertTree := (.conflictDup 2 4 6 8)
theorem t123887_ok : checkTreeNode 12 85 12 [1,5,11,4,0,2,8,7,0,9,3] [] [] t123887 = true := by
  decide +kernel
def t123886 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123886_ok : checkTreeNode 12 85 12 [1,5,0,4,0,2,8,7,0,9,3] [11] [] t123886 = true := by
  decide +kernel
def t123885 : CertTree := (.branch false t161937 [(2,t161938),(4,t161939),(7,t161940)])
theorem t123885_ok : checkTreeNode 12 85 12 [1,5,0,4,0,2,7,0,10,8,3] [] [] t123885 = true := by
  dsimp only [t123885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161937_ok,t161938_ok,t161939_ok,t161940_ok]
  decide +kernel
def t123884 : CertTree := (.branch false t161933 [(2,t161934),(4,t161935),(8,t161936)])
theorem t123884_ok : checkTreeNode 12 85 12 [1,5,0,4,0,2,7,10,0,8,3] [] [] t123884 = true := by
  dsimp only [t123884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161933_ok,t161934_ok,t161935_ok,t161936_ok]
  decide +kernel
def t86860 : CertTree := (.branch false t123914 [(2,t123915),(4,t123916),(6,t123917)])
theorem t86860_ok : checkTreeNode 12 85 11 [1,7,0,4,0,2,0,5,10,6,3] [] [] t86860 = true := by
  dsimp only [t86860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123914_ok,t123915_ok,t123916_ok,t123917_ok]
  decide +kernel
def t86859 : CertTree := (.branch false t123910 [(2,t123911),(4,t123912),(8,t123913)])
theorem t86859_ok : checkTreeNode 12 85 11 [1,7,0,4,0,2,10,5,0,6,3] [] [] t86859 = true := by
  dsimp only [t86859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123910_ok,t123911_ok,t123912_ok,t123913_ok]
  decide +kernel
def t86858 : CertTree := (.branch false t123906 [(2,t123907),(6,t123908),(8,t123909)])
theorem t86858_ok : checkTreeNode 12 85 11 [1,7,0,4,10,2,0,5,0,6,3] [] [] t86858 = true := by
  dsimp only [t86858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123906_ok,t123907_ok,t123908_ok,t123909_ok]
  decide +kernel
def t86857 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t86857_ok : checkTreeNode 12 85 11 [1,7,10,4,0,2,0,5,0,6,3] [] [] t86857 = true := by
  decide +kernel
def t86856 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86856_ok : checkTreeNode 12 85 11 [1,7,0,4,0,2,0,5,0,6,3] [10] [] t86856 = true := by
  decide +kernel
def t86855 : CertTree := (.conflictDup 5 8 8 10)
theorem t86855_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,10,5,9,8,3] [] [] t86855 = true := by
  decide +kernel
def t86854 : CertTree := (.conflictDup 3 5 7 9)
theorem t86854_ok : checkTreeNode 12 85 11 [1,6,0,4,10,2,0,5,9,8,3] [] [] t86854 = true := by
  decide +kernel
def t86853 : CertTree := (.conflictDup 1 4 8 11)
theorem t86853_ok : checkTreeNode 12 85 11 [1,6,10,4,0,2,0,5,9,8,3] [] [] t86853 = true := by
  decide +kernel
def t86852 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86852_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,0,5,9,8,3] [10] [] t86852 = true := by
  decide +kernel
def t86851 : CertTree := (.conflictDup 5 7 9 11)
theorem t86851_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,10,5,8,9,3] [] [] t86851 = true := by
  decide +kernel
def t86850 : CertTree := (.conflictDup 4 6 9 11)
theorem t86850_ok : checkTreeNode 12 85 11 [1,6,0,4,10,2,0,5,8,9,3] [] [] t86850 = true := by
  decide +kernel
def t86849 : CertTree := (.conflictDup 1 4 8 11)
theorem t86849_ok : checkTreeNode 12 85 11 [1,6,10,4,0,2,0,5,8,9,3] [] [] t86849 = true := by
  decide +kernel
def t86848 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86848_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,0,5,8,9,3] [10] [] t86848 = true := by
  decide +kernel
def t86847 : CertTree := (.conflictDup 5 8 8 11)
theorem t86847_ok : checkTreeNode 12 85 11 [1,0,0,4,0,2,5,10,8,6,3] [] [] t86847 = true := by
  decide +kernel
def t86846 : CertTree := (.conflictDup 4 7 8 11)
theorem t86846_ok : checkTreeNode 12 85 11 [1,0,0,4,10,2,5,0,8,6,3] [] [] t86846 = true := by
  decide +kernel
def t86845 : CertTree := (.conflictDup 2 4 8 10)
theorem t86845_ok : checkTreeNode 12 85 11 [1,0,10,4,0,2,5,0,8,6,3] [] [] t86845 = true := by
  decide +kernel
def t86844 : CertTree := (.advance 0 2 t123905)
theorem t86844_ok : checkTreeNode 12 85 11 [1,10,0,4,0,2,5,0,8,6,3] [] [] t86844 = true := by
  dsimp only [t86844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123905_ok]
  decide +kernel
def t86843 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t86843_ok : checkTreeNode 12 85 11 [1,0,0,4,0,2,5,0,8,6,3] [10] [] t86843 = true := by
  decide +kernel
def t86842 : CertTree := (.branch false t123901 [(2,t123902),(4,t123903),(6,t123904)])
theorem t86842_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,0,9,8,7,3] [] [] t86842 = true := by
  dsimp only [t86842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123901_ok,t123902_ok,t123903_ok,t123904_ok]
  decide +kernel
def t86841 : CertTree := (.advance 5 7 t123900)
theorem t86841_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,9,0,8,7,3] [] [] t86841 = true := by
  dsimp only [t86841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123900_ok]
  decide +kernel
def t86840 : CertTree := (.branch false t123896 [(2,t123897),(4,t123898),(6,t123899)])
theorem t86840_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,0,8,9,7,3] [] [] t86840 = true := by
  dsimp only [t86840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123896_ok,t123897_ok,t123898_ok,t123899_ok]
  decide +kernel
def t86839 : CertTree := (.advance 5 7 t123895)
theorem t86839_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,9,8,0,7,3] [] [] t86839 = true := by
  dsimp only [t86839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123895_ok]
  decide +kernel
def t86838 : CertTree := (.advance 4 6 t123894)
theorem t86838_ok : checkTreeNode 12 85 11 [1,5,0,4,9,2,0,8,0,7,3] [] [] t86838 = true := by
  dsimp only [t86838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123894_ok]
  decide +kernel
def t86837 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t86837_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,10,9,7,8,3] [] [] t86837 = true := by
  decide +kernel
def t86836 : CertTree := (.conflictDup 3 6 7 9)
theorem t86836_ok : checkTreeNode 12 85 11 [1,5,0,4,10,2,0,9,7,8,3] [] [] t86836 = true := by
  decide +kernel
def t86835 : CertTree := (.conflictDup 1 3 8 10)
theorem t86835_ok : checkTreeNode 12 85 11 [1,5,10,4,0,2,0,9,7,8,3] [] [] t86835 = true := by
  decide +kernel
def t86834 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86834_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,0,9,7,8,3] [10] [] t86834 = true := by
  decide +kernel
def t86833 : CertTree := (.conflictDup 5 7 9 11)
theorem t86833_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,10,8,7,9,3] [] [] t86833 = true := by
  decide +kernel
def t86832 : CertTree := (.conflictDup 4 6 9 11)
theorem t86832_ok : checkTreeNode 12 85 11 [1,5,0,4,10,2,0,8,7,9,3] [] [] t86832 = true := by
  decide +kernel
def t86831 : CertTree := (.conflictDup 1 4 8 11)
theorem t86831_ok : checkTreeNode 12 85 11 [1,5,10,4,0,2,0,8,7,9,3] [] [] t86831 = true := by
  decide +kernel
def t86830 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86830_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,0,8,7,9,3] [10] [] t86830 = true := by
  decide +kernel
def t86829 : CertTree := (.branch false t123890 [(2,t123891),(4,t123892),(7,t123893)])
theorem t86829_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,8,0,7,9,3] [] [] t86829 = true := by
  dsimp only [t86829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123890_ok,t123891_ok,t123892_ok,t123893_ok]
  decide +kernel
def t86828 : CertTree := (.conflictDup 6 8 8 10)
theorem t86828_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,10,7,9,8,3] [] [] t86828 = true := by
  decide +kernel
def t86827 : CertTree := (.conflictDup 3 6 7 9)
theorem t86827_ok : checkTreeNode 12 85 11 [1,5,0,4,10,2,0,7,9,8,3] [] [] t86827 = true := by
  decide +kernel
def t86826 : CertTree := (.conflictDup 0 4 8 11)
theorem t86826_ok : checkTreeNode 12 85 11 [1,5,10,4,0,2,0,7,9,8,3] [] [] t86826 = true := by
  decide +kernel
def t86825 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86825_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,0,7,9,8,3] [10] [] t86825 = true := by
  decide +kernel
def t86824 : CertTree := (.conflictDup 5 7 9 11)
theorem t86824_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,10,7,8,9,3] [] [] t86824 = true := by
  decide +kernel
def t86823 : CertTree := (.conflictDup 4 6 9 11)
theorem t86823_ok : checkTreeNode 12 85 11 [1,5,0,4,10,2,0,7,8,9,3] [] [] t86823 = true := by
  decide +kernel
def t86822 : CertTree := (.conflictDup 0 4 8 11)
theorem t86822_ok : checkTreeNode 12 85 11 [1,5,10,4,0,2,0,7,8,9,3] [] [] t86822 = true := by
  decide +kernel
def t86821 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86821_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,0,7,8,9,3] [10] [] t86821 = true := by
  decide +kernel
def t86820 : CertTree := (.branch false t123886 [(2,t123887),(4,t123888),(8,t123889)])
theorem t86820_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,8,7,0,9,3] [] [] t86820 = true := by
  dsimp only [t86820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123886_ok,t123887_ok,t123888_ok,t123889_ok]
  decide +kernel
def t86819 : CertTree := (.advance 9 11 t123885)
theorem t86819_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,7,0,10,8,3] [] [] t86819 = true := by
  dsimp only [t86819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123885_ok]
  decide +kernel
def t86818 : CertTree := (.advance 9 11 t123884)
theorem t86818_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,7,10,0,8,3] [] [] t86818 = true := by
  dsimp only [t86818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123884_ok]
  decide +kernel
def t86817 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t86817_ok : checkTreeNode 12 85 11 [1,5,0,4,10,2,7,0,0,8,3] [] [] t86817 = true := by
  decide +kernel
def t86816 : CertTree := (.dual 5 [(1,p 0xba6420e21061e3148)] [])
theorem t86816_ok : checkTreeNode 12 85 11 [1,5,10,4,0,2,7,0,0,8,3] [] [] t86816 = true := by
  decide +kernel
def t86815 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86815_ok : checkTreeNode 12 85 11 [1,5,0,4,0,2,7,0,0,8,3] [10] [] t86815 = true := by
  decide +kernel
def t50928 : CertTree := (.branch false t86856 [(2,t86857),(4,t86858),(6,t86859),(8,t86860)])
theorem t50928_ok : checkTreeNode 12 85 10 [1,7,0,4,0,2,0,5,0,6,3] [] [] t50928 = true := by
  dsimp only [t50928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86856_ok,t86857_ok,t86858_ok,t86859_ok,t86860_ok]
  decide +kernel
def t50927 : CertTree := (.branch false t86852 [(2,t86853),(4,t86854),(6,t86855)])
theorem t50927_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,5,9,8,3] [] [] t50927 = true := by
  dsimp only [t50927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86852_ok,t86853_ok,t86854_ok,t86855_ok]
  decide +kernel
def t50926 : CertTree := (.conflictDup 5 7 9 11)
theorem t50926_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,9,5,0,8,3] [] [] t50926 = true := by
  decide +kernel
def t50925 : CertTree := (.conflictDup 4 6 9 11)
theorem t50925_ok : checkTreeNode 12 85 10 [1,6,0,4,9,2,0,5,0,8,3] [] [] t50925 = true := by
  decide +kernel
def t50924 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t50924_ok : checkTreeNode 12 85 10 [1,6,9,4,0,2,0,5,0,8,3] [] [] t50924 = true := by
  decide +kernel
def t50923 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50923_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,5,0,8,3] [9] [] t50923 = true := by
  decide +kernel
def t50922 : CertTree := (.branch false t86848 [(2,t86849),(4,t86850),(6,t86851)])
theorem t50922_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,5,8,9,3] [] [] t50922 = true := by
  dsimp only [t50922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86848_ok,t86849_ok,t86850_ok,t86851_ok]
  decide +kernel
def t50921 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50921_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,9,5,8,0,3] [] [] t50921 = true := by
  decide +kernel
def t50920 : CertTree := (.conflictDup 3 5 7 9)
theorem t50920_ok : checkTreeNode 12 85 10 [1,6,0,4,9,2,0,5,8,0,3] [] [] t50920 = true := by
  decide +kernel
def t50919 : CertTree := (.conflictDup 2 4 7 9)
theorem t50919_ok : checkTreeNode 12 85 10 [1,6,9,4,0,2,0,5,8,0,3] [] [] t50919 = true := by
  decide +kernel
def t50918 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t50918_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,5,8,0,3] [9] [] t50918 = true := by
  decide +kernel
def t50917 : CertTree := (.branch false t86843 [(1,t86844),(2,t86845),(4,t86846),(7,t86847)])
theorem t50917_ok : checkTreeNode 12 85 10 [1,0,0,4,0,2,5,0,8,6,3] [] [] t50917 = true := by
  dsimp only [t50917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86843_ok,t86844_ok,t86845_ok,t86846_ok,t86847_ok]
  decide +kernel
def t50916 : CertTree := (.advance 9 11 t86842)
theorem t50916_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,0,9,8,7,3] [] [] t50916 = true := by
  dsimp only [t50916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86842_ok]
  decide +kernel
def t50915 : CertTree := (.advance 9 11 t86841)
theorem t50915_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,9,0,8,7,3] [] [] t50915 = true := by
  dsimp only [t50915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86841_ok]
  decide +kernel
def t50914 : CertTree := (.conflictDup 3 6 8 10)
theorem t50914_ok : checkTreeNode 12 85 10 [1,5,0,4,9,2,0,0,8,7,3] [] [] t50914 = true := by
  decide +kernel
def t50913 : CertTree := (.conflictDup 1 4 8 11)
theorem t50913_ok : checkTreeNode 12 85 10 [1,5,9,4,0,2,0,0,8,7,3] [] [] t50913 = true := by
  decide +kernel
def t50912 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50912_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,0,0,8,7,3] [9] [] t50912 = true := by
  decide +kernel
def t50911 : CertTree := (.advance 9 11 t86840)
theorem t50911_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,0,8,9,7,3] [] [] t50911 = true := by
  dsimp only [t50911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86840_ok]
  decide +kernel
def t50910 : CertTree := (.advance 9 11 t86839)
theorem t50910_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,9,8,0,7,3] [] [] t50910 = true := by
  dsimp only [t50910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86839_ok]
  decide +kernel
def t50909 : CertTree := (.advance 9 11 t86838)
theorem t50909_ok : checkTreeNode 12 85 10 [1,5,0,4,9,2,0,8,0,7,3] [] [] t50909 = true := by
  dsimp only [t50909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86838_ok]
  decide +kernel
def t50908 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t50908_ok : checkTreeNode 12 85 10 [1,5,9,4,0,2,0,8,0,7,3] [] [] t50908 = true := by
  decide +kernel
def t50907 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50907_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,0,8,0,7,3] [9] [] t50907 = true := by
  decide +kernel
def t50906 : CertTree := (.branch false t86834 [(2,t86835),(4,t86836),(6,t86837)])
theorem t50906_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,0,9,7,8,3] [] [] t50906 = true := by
  dsimp only [t50906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86834_ok,t86835_ok,t86836_ok,t86837_ok]
  decide +kernel
def t50905 : CertTree := (.conflictDup 5 7 9 11)
theorem t50905_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,9,0,7,8,3] [] [] t50905 = true := by
  decide +kernel
def t50904 : CertTree := (.conflictDup 4 6 9 11)
theorem t50904_ok : checkTreeNode 12 85 10 [1,5,0,4,9,2,0,0,7,8,3] [] [] t50904 = true := by
  decide +kernel
def t50903 : CertTree := (.conflictDup 1 4 8 11)
theorem t50903_ok : checkTreeNode 12 85 10 [1,5,9,4,0,2,0,0,7,8,3] [] [] t50903 = true := by
  decide +kernel
def t50902 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50902_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,0,0,7,8,3] [9] [] t50902 = true := by
  decide +kernel
def t50901 : CertTree := (.branch false t86830 [(2,t86831),(4,t86832),(6,t86833)])
theorem t50901_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,0,8,7,9,3] [] [] t50901 = true := by
  dsimp only [t50901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86830_ok,t86831_ok,t86832_ok,t86833_ok]
  decide +kernel
def t50900 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50900_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,9,8,7,0,3] [] [] t50900 = true := by
  decide +kernel
def t50899 : CertTree := (.conflictDup 3 6 7 9)
theorem t50899_ok : checkTreeNode 12 85 10 [1,5,0,4,9,2,0,8,7,0,3] [] [] t50899 = true := by
  decide +kernel
def t50898 : CertTree := (.conflictDup 0 3 7 9)
theorem t50898_ok : checkTreeNode 12 85 10 [1,5,9,4,0,2,0,8,7,0,3] [] [] t50898 = true := by
  decide +kernel
def t50897 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t50897_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,0,8,7,0,3] [9] [] t50897 = true := by
  decide +kernel
def t50896 : CertTree := (.advance 5 7 t86829)
theorem t50896_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,8,0,7,9,3] [] [] t50896 = true := by
  dsimp only [t50896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86829_ok]
  decide +kernel
def t50895 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50895_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,8,9,7,0,3] [] [] t50895 = true := by
  decide +kernel
def t50894 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2),(1111,p 0x5294)] [])
theorem t50894_ok : checkTreeNode 12 85 10 [1,5,0,4,9,2,8,0,7,0,3] [] [] t50894 = true := by
  decide +kernel
def t50893 : CertTree := (.dual 10001 [(1667,p 0x172d4926420e21061e3148),(833,p 0x5cb5249908388418314a)] [])
theorem t50893_ok : checkTreeNode 12 85 10 [1,5,9,4,0,2,8,0,7,0,3] [] [] t50893 = true := by
  decide +kernel
def t50892 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t50892_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,8,0,7,0,3] [9] [] t50892 = true := by
  decide +kernel
def t50891 : CertTree := (.branch false t86825 [(2,t86826),(4,t86827),(6,t86828)])
theorem t50891_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,0,7,9,8,3] [] [] t50891 = true := by
  dsimp only [t50891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86825_ok,t86826_ok,t86827_ok,t86828_ok]
  decide +kernel
def t50890 : CertTree := (.conflictDup 5 7 9 11)
theorem t50890_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,9,7,0,8,3] [] [] t50890 = true := by
  decide +kernel
def t50889 : CertTree := (.conflictDup 4 6 9 11)
theorem t50889_ok : checkTreeNode 12 85 10 [1,5,0,4,9,2,0,7,0,8,3] [] [] t50889 = true := by
  decide +kernel
def t50888 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t50888_ok : checkTreeNode 12 85 10 [1,5,9,4,0,2,0,7,0,8,3] [] [] t50888 = true := by
  decide +kernel
def t50887 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50887_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,0,7,0,8,3] [9] [] t50887 = true := by
  decide +kernel
def t50886 : CertTree := (.branch false t86821 [(2,t86822),(4,t86823),(6,t86824)])
theorem t50886_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,0,7,8,9,3] [] [] t50886 = true := by
  dsimp only [t50886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86821_ok,t86822_ok,t86823_ok,t86824_ok]
  decide +kernel
def t50885 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50885_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,9,7,8,0,3] [] [] t50885 = true := by
  decide +kernel
def t50884 : CertTree := (.conflictDup 3 6 7 9)
theorem t50884_ok : checkTreeNode 12 85 10 [1,5,0,4,9,2,0,7,8,0,3] [] [] t50884 = true := by
  decide +kernel
def t50883 : CertTree := (.conflictDup 0 3 7 9)
theorem t50883_ok : checkTreeNode 12 85 10 [1,5,9,4,0,2,0,7,8,0,3] [] [] t50883 = true := by
  decide +kernel
def t50882 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t50882_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,0,7,8,0,3] [9] [] t50882 = true := by
  decide +kernel
def t50881 : CertTree := (.advance 5 7 t86820)
theorem t50881_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,8,7,0,9,3] [] [] t50881 = true := by
  dsimp only [t50881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86820_ok]
  decide +kernel
def t50880 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50880_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,8,7,9,0,3] [] [] t50880 = true := by
  decide +kernel
def t50879 : CertTree := (.conflictDup 3 6 6 8)
theorem t50879_ok : checkTreeNode 12 85 10 [1,5,0,4,9,2,8,7,0,0,3] [] [] t50879 = true := by
  decide +kernel
def t50878 : CertTree := (.conflictDup 0 3 6 8)
theorem t50878_ok : checkTreeNode 12 85 10 [1,5,9,4,0,2,8,7,0,0,3] [] [] t50878 = true := by
  decide +kernel
def t50877 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t50877_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,8,7,0,0,3] [9] [] t50877 = true := by
  decide +kernel
def t50876 : CertTree := (.branch false t86815 [(2,t86816),(4,t86817),(7,t86818),(8,t86819)])
theorem t50876_ok : checkTreeNode 12 85 10 [1,5,0,4,0,2,7,0,0,8,3] [] [] t50876 = true := by
  dsimp only [t50876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86815_ok,t86816_ok,t86817_ok,t86818_ok,t86819_ok]
  decide +kernel
def t26627 : CertTree := (.advance 9 11 t50928)
theorem t26627_ok : checkTreeNode 12 85 9 [1,7,0,4,0,2,0,5,0,6,3] [] [] t26627 = true := by
  dsimp only [t26627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50928_ok]
  decide +kernel
def t26626 : CertTree := (.branch false t50923 [(2,t50924),(4,t50925),(6,t50926),(8,t50927)])
theorem t26626_ok : checkTreeNode 12 85 9 [1,6,0,4,0,2,0,5,0,8,3] [] [] t26626 = true := by
  dsimp only [t26626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50923_ok,t50924_ok,t50925_ok,t50926_ok,t50927_ok]
  decide +kernel
def t26625 : CertTree := (.branch false t50918 [(2,t50919),(4,t50920),(6,t50921),(9,t50922)])
theorem t26625_ok : checkTreeNode 12 85 9 [1,6,0,4,0,2,0,5,8,0,3] [] [] t26625 = true := by
  dsimp only [t26625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50918_ok,t50919_ok,t50920_ok,t50921_ok,t50922_ok]
  decide +kernel
def t26624 : CertTree := (.dual 20 [(1,p 0x175cb4a05a4e2d262241483c618830c2),(1,p 0x175cb4a04a4e25261e314824418820c2),(1,p 0xa52818c6)] [])
theorem t26624_ok : checkTreeNode 12 85 9 [1,6,0,4,0,2,8,5,0,0,3] [] [] t26624 = true := by
  decide +kernel
def t26623 : CertTree := (.dual 9998 [(500,p 0x175cb4a0b94730939441c834618830c2),(333,p 0x175cb4a0992730839439c834618830c2),(1334,p 0x2a4a52)] [])
theorem t26623_ok : checkTreeNode 12 85 9 [1,6,0,4,8,2,0,5,0,0,3] [] [] t26623 = true := by
  decide +kernel
def t26622 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t26622_ok : checkTreeNode 12 85 9 [1,6,8,4,0,2,0,5,0,0,3] [] [] t26622 = true := by
  decide +kernel
def t26621 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t26621_ok : checkTreeNode 12 85 9 [1,6,0,4,0,2,0,5,0,0,3] [8] [] t26621 = true := by
  decide +kernel
def t26620 : CertTree := (.advance 9 11 t50917)
theorem t26620_ok : checkTreeNode 12 85 9 [1,0,0,4,0,2,5,0,8,6,3] [] [] t26620 = true := by
  dsimp only [t26620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50917_ok]
  decide +kernel
def t26619 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(834,p 0x48a1082)] [])
theorem t26619_ok : checkTreeNode 12 85 9 [1,0,0,4,0,2,5,8,0,6,3] [] [] t26619 = true := by
  decide +kernel
def t26618 : CertTree := (.dual 9998 [(294,p 0xbae5a0e290614828841079a3082),(294,p 0x5d7290712830941469a3082),(294,p 0x174c841c38e1882),(294,p 0x5c942038e1882),(883,p 0x4c842038a1082)] [])
theorem t26618_ok : checkTreeNode 12 85 9 [1,0,0,4,8,2,5,0,0,6,3] [] [] t26618 = true := by
  decide +kernel
def t26617 : CertTree := (.dual 9996 [(526,p 0xbae5a0e2d062241481ca31a3082),(263,p 0xbae4a0e25061e394818a3122082),(527,p 0x1321080a1082),(1052,p 0x25290a1082)] [])
theorem t26617_ok : checkTreeNode 12 85 9 [1,0,8,4,0,2,5,0,0,6,3] [] [] t26617 = true := by
  decide +kernel
def t26616 : CertTree := (.conflictDup 0 2 9 11)
theorem t26616_ok : checkTreeNode 12 85 9 [1,8,0,4,0,2,5,0,0,6,3] [] [] t26616 = true := by
  decide +kernel
def t26615 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t26615_ok : checkTreeNode 12 85 9 [1,0,0,4,0,2,5,0,0,6,3] [8] [] t26615 = true := by
  decide +kernel
def t26614 : CertTree := (.branch false t50912 [(2,t50913),(4,t50914),(6,t50915),(7,t50916)])
theorem t26614_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,0,0,8,7,3] [] [] t26614 = true := by
  dsimp only [t26614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50912_ok,t50913_ok,t50914_ok,t50915_ok,t50916_ok]
  decide +kernel
def t26613 : CertTree := (.branch false t50907 [(2,t50908),(4,t50909),(6,t50910),(8,t50911)])
theorem t26613_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,0,8,0,7,3] [] [] t26613 = true := by
  dsimp only [t26613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50907_ok,t50908_ok,t50909_ok,t50910_ok,t50911_ok]
  decide +kernel
def t26612 : CertTree := (.conflictDup 5 7 9 11)
theorem t26612_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,8,0,0,7,3] [] [] t26612 = true := by
  decide +kernel
def t26611 : CertTree := (.conflictDup 4 6 9 11)
theorem t26611_ok : checkTreeNode 12 85 9 [1,5,0,4,8,2,0,0,0,7,3] [] [] t26611 = true := by
  decide +kernel
def t26610 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t26610_ok : checkTreeNode 12 85 9 [1,5,8,4,0,2,0,0,0,7,3] [] [] t26610 = true := by
  decide +kernel
def t26609 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t26609_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,0,0,0,7,3] [8] [] t26609 = true := by
  decide +kernel
def t26608 : CertTree := (.branch false t50902 [(2,t50903),(4,t50904),(6,t50905),(7,t50906)])
theorem t26608_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,0,0,7,8,3] [] [] t26608 = true := by
  dsimp only [t26608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50902_ok,t50903_ok,t50904_ok,t50905_ok,t50906_ok]
  decide +kernel
def t26607 : CertTree := (.branch false t50897 [(2,t50898),(4,t50899),(6,t50900),(9,t50901)])
theorem t26607_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,0,8,7,0,3] [] [] t26607 = true := by
  dsimp only [t26607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50897_ok,t50898_ok,t50899_ok,t50900_ok,t50901_ok]
  decide +kernel
def t26606 : CertTree := (.branch false t50892 [(2,t50893),(4,t50894),(7,t50895),(9,t50896)])
theorem t26606_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,8,0,7,0,3] [] [] t26606 = true := by
  dsimp only [t26606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50892_ok,t50893_ok,t50894_ok,t50895_ok,t50896_ok]
  decide +kernel
def t26605 : CertTree := (.dual 9998 [(833,p 0x172d492e992730839439c834618830c2),(2500,p 0x2d4a2239ce)] [])
theorem t26605_ok : checkTreeNode 12 85 9 [1,5,0,4,8,2,0,0,7,0,3] [] [] t26605 = true := by
  decide +kernel
def t26604 : CertTree := (.dual 9 [(1,p 0x5cb524aa649cc3c62902946),(1,p 0x2e5a924cf1ce61a2948)] [])
theorem t26604_ok : checkTreeNode 12 85 9 [1,5,8,4,0,2,0,0,7,0,3] [] [] t26604 = true := by
  decide +kernel
def t26603 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t26603_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,0,0,7,0,3] [8] [] t26603 = true := by
  decide +kernel
def t26602 : CertTree := (.branch false t50887 [(2,t50888),(4,t50889),(6,t50890),(8,t50891)])
theorem t26602_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,0,7,0,8,3] [] [] t26602 = true := by
  dsimp only [t26602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50887_ok,t50888_ok,t50889_ok,t50890_ok,t50891_ok]
  decide +kernel
def t26601 : CertTree := (.branch false t50882 [(2,t50883),(4,t50884),(6,t50885),(9,t50886)])
theorem t26601_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,0,7,8,0,3] [] [] t26601 = true := by
  dsimp only [t26601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50882_ok,t50883_ok,t50884_ok,t50885_ok,t50886_ok]
  decide +kernel
def t26600 : CertTree := (.branch false t50877 [(2,t50878),(4,t50879),(8,t50880),(9,t50881)])
theorem t26600_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,8,7,0,0,3] [] [] t26600 = true := by
  dsimp only [t26600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50877_ok,t50878_ok,t50879_ok,t50880_ok,t50881_ok]
  decide +kernel
def t26599 : CertTree := (.dual 9998 [(500,p 0x175cb4a0b94730939441c834618830c2),(333,p 0x175cb4a0992730839439c834618830c2),(1334,p 0x2a4a52)] [])
theorem t26599_ok : checkTreeNode 12 85 9 [1,5,0,4,8,2,0,7,0,0,3] [] [] t26599 = true := by
  decide +kernel
def t26598 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t26598_ok : checkTreeNode 12 85 9 [1,5,8,4,0,2,0,7,0,0,3] [] [] t26598 = true := by
  decide +kernel
def t26597 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t26597_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,0,7,0,0,3] [8] [] t26597 = true := by
  decide +kernel
def t26596 : CertTree := (.advance 5 7 t50876)
theorem t26596_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,7,0,0,8,3] [] [] t26596 = true := by
  dsimp only [t26596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50876_ok]
  decide +kernel
def t26595 : CertTree := (.dual 10003 [(556,p 0x172d492e4a0e25061e394824418820c2),(1111,p 0x172d49264a0e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t26595_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,7,0,8,0,3] [] [] t26595 = true := by
  decide +kernel
def t26594 : CertTree := (.dual 10004 [(182,p 0x175cb4a05a4e2d262241483c618830c2),(909,p 0x175ca4a04a4e25261e394824418820c2),(364,p 0x5d725281e314824418820c2),(2181,p 0x5294)] [])
theorem t26594_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,7,8,0,0,3] [] [] t26594 = true := by
  decide +kernel
def t26593 : CertTree := (.dual 10005 [(148,p 0x175d72d0716830a4144a083c718838c2),(25,p 0x175d72d0716830841442083c718838c2),(378,p 0xbaeb96838b418420a34618820c2),(238,p 0x5d744841c420c24418818c2),(345,p 0x5d544841c420c24418818c2),(238,p 0x2eaa2420e1c318818c2),(534,p 0x2e5252)] [])
theorem t26593_ok : checkTreeNode 12 85 9 [1,5,0,4,8,2,7,0,0,0,3] [] [] t26593 = true := by
  decide +kernel
def t26592 : CertTree := (.dual 4 [(1,p 0x2eaa6420e21061a3148)] [])
theorem t26592_ok : checkTreeNode 12 85 9 [1,5,8,4,0,2,7,0,0,0,3] [] [] t26592 = true := by
  decide +kernel
def t26591 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t26591_ok : checkTreeNode 12 85 9 [1,5,0,4,0,2,7,0,0,0,3] [8] [] t26591 = true := by
  decide +kernel
def t13204 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t13204_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,0,5,7,6,3] [] [] t13204 = true := by
  decide +kernel
def t13203 : CertTree := (.conflictDup 5 7 9 11)
theorem t13203_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,7,5,0,6,3] [] [] t13203 = true := by
  decide +kernel
def t13202 : CertTree := (.conflictDup 4 6 9 11)
theorem t13202_ok : checkTreeNode 12 85 8 [1,0,0,4,7,2,0,5,0,6,3] [] [] t13202 = true := by
  decide +kernel
def t13201 : CertTree := (.dual 10005 [(233,p 0xb9694172ce62241481ca31a3082),(697,p 0xb96941320e61e314814a3122082),(582,p 0x5c94a0890730d18a4122082)] [])
theorem t13201_ok : checkTreeNode 12 85 8 [1,0,7,4,0,2,0,5,0,6,3] [] [] t13201 = true := by
  decide +kernel
def t13200 : CertTree := (.advance 0 2 t26627)
theorem t13200_ok : checkTreeNode 12 85 8 [1,7,0,4,0,2,0,5,0,6,3] [] [] t13200 = true := by
  dsimp only [t13200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26627_ok]
  decide +kernel
def t13199 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t13199_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,0,5,0,6,3] [7] [] t13199 = true := by
  decide +kernel
def t13198 : CertTree := (.branch false t26621 [(2,t26622),(4,t26623),(6,t26624),(8,t26625),(9,t26626)])
theorem t13198_ok : checkTreeNode 12 85 8 [1,6,0,4,0,2,0,5,0,0,3] [] [] t13198 = true := by
  dsimp only [t13198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26621_ok,t26622_ok,t26623_ok,t26624_ok,t26625_ok,t26626_ok]
  decide +kernel
def t13197 : CertTree := (.branch false t26615 [(1,t26616),(2,t26617),(4,t26618),(7,t26619),(8,t26620)])
theorem t13197_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,5,0,0,6,3] [] [] t13197 = true := by
  dsimp only [t13197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26615_ok,t26616_ok,t26617_ok,t26618_ok,t26619_ok,t26620_ok]
  decide +kernel
def t13196 : CertTree := (.branch false t26609 [(2,t26610),(4,t26611),(6,t26612),(7,t26613),(8,t26614)])
theorem t13196_ok : checkTreeNode 12 85 8 [1,5,0,4,0,2,0,0,0,7,3] [] [] t13196 = true := by
  dsimp only [t13196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26609_ok,t26610_ok,t26611_ok,t26612_ok,t26613_ok,t26614_ok]
  decide +kernel
def t13195 : CertTree := (.branch false t26603 [(2,t26604),(4,t26605),(6,t26606),(7,t26607),(9,t26608)])
theorem t13195_ok : checkTreeNode 12 85 8 [1,5,0,4,0,2,0,0,7,0,3] [] [] t13195 = true := by
  dsimp only [t13195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26603_ok,t26604_ok,t26605_ok,t26606_ok,t26607_ok,t26608_ok]
  decide +kernel
def t13194 : CertTree := (.branch false t26597 [(2,t26598),(4,t26599),(6,t26600),(8,t26601),(9,t26602)])
theorem t13194_ok : checkTreeNode 12 85 8 [1,5,0,4,0,2,0,7,0,0,3] [] [] t13194 = true := by
  dsimp only [t13194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26597_ok,t26598_ok,t26599_ok,t26600_ok,t26601_ok,t26602_ok]
  decide +kernel
def t13193 : CertTree := (.branch false t26591 [(2,t26592),(4,t26593),(7,t26594),(8,t26595),(9,t26596)])
theorem t13193_ok : checkTreeNode 12 85 8 [1,5,0,4,0,2,7,0,0,0,3] [] [] t13193 = true := by
  dsimp only [t13193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26591_ok,t26592_ok,t26593_ok,t26594_ok,t26595_ok,t26596_ok]
  decide +kernel
def t13192 : CertTree := (.dual 9999 [(833,p 0x2ebae992730839441c834618830c2),(834,p 0xba689e39cc),(833,p 0xba64210),(1667,p 0x2a4a52)] [])
theorem t13192_ok : checkTreeNode 12 85 8 [1,5,0,4,7,2,0,0,0,0,3] [] [] t13192 = true := by
  decide +kernel
def t13191 : CertTree := (.dual 10003 [(167,p 0x2ebae99273111ca40c51862883142),(500,p 0xbaeba641cc3c62902946),(333,p 0x5d75d120e61e3148),(333,p 0x5d74d120e61a2948),(500,p 0x5d74511ce61a2948),(334,p 0x174d1447398314a)] [])
theorem t13191_ok : checkTreeNode 12 85 8 [1,5,7,4,0,2,0,0,0,0,3] [] [] t13191 = true := by
  decide +kernel
def t13190 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t13190_ok : checkTreeNode 12 85 8 [1,5,0,4,0,2,0,0,0,0,3] [7] [] t13190 = true := by
  decide +kernel
def t5832 : CertTree := (.branch false t13199 [(1,t13200),(2,t13201),(4,t13202),(6,t13203),(8,t13204)])
theorem t5832_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,0,5,0,6,3] [] [] t5832 = true := by
  dsimp only [t5832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13199_ok,t13200_ok,t13201_ok,t13202_ok,t13203_ok,t13204_ok]
  decide +kernel
def t5831 : CertTree := (.dual 9998 [(270,p 0x2e5a922d482e59cc4c929069a3082),(271,p 0x2e5a922d482641cc3c62905922082),(810,p 0x2e5a922d482641cc3462904922082),(203,p 0xb96a48d18a40a1082)] [])
theorem t5831_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,0,5,6,0,3] [] [] t5831 = true := by
  decide +kernel
def t5830 : CertTree := (.dual 13 [(1,p 0x2eb96940b49c5a4c4482907962882),(1,p 0x5c94a448a1082)] [])
theorem t5830_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,6,5,0,0,3] [] [] t5830 = true := by
  decide +kernel
def t5829 : CertTree := (.dual 9998 [(294,p 0x2eb96941728e614728839079a3082),(294,p 0x2eb96941524e612728739069a3082),(294,p 0x175c94a088e730739438e1882),(294,p 0x175c94a078e730739438e1882),(883,p 0x5c94a438a1082),(882,p 0x5294)] [])
theorem t5829_ok : checkTreeNode 12 85 7 [1,0,0,4,6,2,0,5,0,0,3] [] [] t5829 = true := by
  decide +kernel
def t5828 : CertTree := (.dual 10002 [(119,p 0x2eb9694172ce622414820a31e3882),(179,p 0x2eb96941320e61e314818a3122082),(892,p 0x2eb96941320e61e314814a3122082),(179,p 0x2eb94941120e61a314814a3122082),(179,p 0x1725292241cc18a5122082)] [])
theorem t5828_ok : checkTreeNode 12 85 7 [1,0,6,4,0,2,0,5,0,0,3] [] [] t5828 = true := by
  decide +kernel
def t5827 : CertTree := (.advance 0 2 t13198)
theorem t5827_ok : checkTreeNode 12 85 7 [1,6,0,4,0,2,0,5,0,0,3] [] [] t5827 = true := by
  dsimp only [t5827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13198_ok]
  decide +kernel
def t5826 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc4472906962882),(1,p 0x5d72d282641cc3c62905922082),(2,p 0x5d72d282241cc3c62904922082),(3,p 0x172d292239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t5826_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,0,5,0,0,3] [6] [] t5826 = true := by
  decide +kernel
def t5825 : CertTree := (.advance 5 7 t13197)
theorem t5825_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,5,0,0,6,3] [] [] t5825 = true := by
  dsimp only [t5825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13197_ok]
  decide +kernel
def t5824 : CertTree := (.dual 40 [(1,p 0x2e5a925cb41c5a0c3c72906922082),(4,p 0x2e5a9254941c4a0c3c72906922082),(5,p 0x2d4a0a1082)] [])
theorem t5824_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,5,0,6,0,3] [] [] t5824 = true := by
  decide +kernel
def t5823 : CertTree := (.dual 13 [(1,p 0x2eb96940b49c5a4c4482907962882),(1,p 0x5c94a448a1082)] [])
theorem t5823_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,5,6,0,0,3] [] [] t5823 = true := by
  decide +kernel
def t5822 : CertTree := (.dual 48 [(2,p 0x175d72d071283084146962882),(1,p 0xbaeb9283884185922082),(2,p 0xbaeb9083884184922082),(3,p 0x5d744841c38e1882),(1,p 0x5a9421080a1082)] [])
theorem t5822_ok : checkTreeNode 12 85 7 [1,0,0,4,6,2,5,0,0,0,3] [] [] t5822 = true := by
  decide +kernel
def t5821 : CertTree := (.dual 10003 [(417,p 0x2ebae520e25061e39481ca3122082),(625,p 0x2ebaa4a0e21061e314818a3122082),(625,p 0x175d3210710830d14a4122082)] [])
theorem t5821_ok : checkTreeNode 12 85 7 [1,0,6,4,0,2,5,0,0,0,3] [] [] t5821 = true := by
  decide +kernel
def t5820 : CertTree := (.conflictDup 0 2 5 7)
theorem t5820_ok : checkTreeNode 12 85 7 [1,6,0,4,0,2,5,0,0,0,3] [] [] t5820 = true := by
  decide +kernel
def t5819 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c4472906962882),(1,p 0x5d75c941c420c3c62905922082),(2,p 0x5d75c841c420c3c62904922082),(3,p 0x2eba2420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t5819_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,5,0,0,0,3] [6] [] t5819 = true := by
  decide +kernel
def t5818 : CertTree := (.branch false t13190 [(2,t13191),(4,t13192),(6,t13193),(7,t13194),(8,t13195),(9,t13196)])
theorem t5818_ok : checkTreeNode 12 85 7 [1,5,0,4,0,2,0,0,0,0,3] [] [] t5818 = true := by
  dsimp only [t5818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13190_ok,t13191_ok,t13192_ok,t13193_ok,t13194_ok,t13195_ok,t13196_ok]
  decide +kernel
def t2142 : CertTree := (.branch false t5826 [(1,t5827),(2,t5828),(4,t5829),(6,t5830),(8,t5831),(9,t5832)])
theorem t2142_ok : checkTreeNode 12 85 6 [1,0,0,4,0,2,0,5,0,0,3] [] [] t2142 = true := by
  dsimp only [t2142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5826_ok,t5827_ok,t5828_ok,t5829_ok,t5830_ok,t5831_ok,t5832_ok]
  decide +kernel
def t2141 : CertTree := (.branch false t5819 [(1,t5820),(2,t5821),(4,t5822),(7,t5823),(8,t5824),(9,t5825)])
theorem t2141_ok : checkTreeNode 12 85 6 [1,0,0,4,0,2,5,0,0,0,3] [] [] t2141 = true := by
  dsimp only [t2141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5819_ok,t5820_ok,t5821_ok,t5822_ok,t5823_ok,t5824_ok,t5825_ok]
  decide +kernel
def t2140 : CertTree := (.dual 10004 [(365,p 0x5d75d72ce614728839079a3082),(208,p 0x5d75d324e610728739069a3082),(104,p 0x2eba6890730739448e1882),(469,p 0x2eba678e730739438e1882),(937,p 0x174c842038a1082),(105,p 0xa5281084),(468,p 0x5294)] [])
theorem t2140_ok : checkTreeNode 12 85 6 [1,0,0,4,5,2,0,0,0,0,3] [] [] t2140 = true := by
  decide +kernel
def t2139 : CertTree := (.dual 10002 [(833,p 0x5d75d324e61e314818a3122082),(500,p 0x5d74d120e61e314818a3122082),(334,p 0xbae9a241cc18a5122082),(333,p 0xa52839ce)] [])
theorem t2139_ok : checkTreeNode 12 85 6 [1,0,5,4,0,2,0,0,0,0,3] [] [] t2139 = true := by
  decide +kernel
def t2138 : CertTree := (.advance 0 2 t5818)
theorem t2138_ok : checkTreeNode 12 85 6 [1,5,0,4,0,2,0,0,0,0,3] [] [] t2138 = true := by
  dsimp only [t2138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5818_ok]
  decide +kernel
end Pure12L85
