import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204291 : CertTree := (.conflictDup 1 3 8 11)
theorem t204291_ok : checkTreeNode 12 85 15 [1,3,14,10,11,5,7,13,9,6,2] [] [] t204291 = true := by
  decide +kernel
def t204290 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204290_ok : checkTreeNode 12 85 15 [1,3,0,10,11,5,7,13,9,6,2] [14] [] t204290 = true := by
  decide +kernel
def t204289 : CertTree := (.conflictDup 1 3 8 10)
theorem t204289_ok : checkTreeNode 12 85 15 [1,3,14,9,7,5,10,13,11,6,2] [] [] t204289 = true := by
  decide +kernel
def t204288 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204288_ok : checkTreeNode 12 85 15 [1,3,0,9,7,5,10,13,11,6,2] [14] [] t204288 = true := by
  decide +kernel
def t192950 : CertTree := (.conflictDup 3 6 7 11)
theorem t192950_ok : checkTreeNode 12 85 14 [1,3,0,10,13,5,7,11,9,6,2] [] [] t192950 = true := by
  decide +kernel
def t192949 : CertTree := (.conflictDup 0 3 8 11)
theorem t192949_ok : checkTreeNode 12 85 14 [1,3,13,10,0,5,7,11,9,6,2] [] [] t192949 = true := by
  decide +kernel
def t192948 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192948_ok : checkTreeNode 12 85 14 [1,3,0,10,0,5,7,11,9,6,2] [13] [] t192948 = true := by
  decide +kernel
def t192947 : CertTree := (.branch false t204290 [(2,t204291)])
theorem t192947_ok : checkTreeNode 12 85 14 [1,3,0,10,11,5,7,13,9,6,2] [] [] t192947 = true := by
  dsimp only [t192947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204290_ok,t204291_ok]
  decide +kernel
def t192946 : CertTree := (.conflictDup 0 3 8 11)
theorem t192946_ok : checkTreeNode 12 85 14 [1,3,13,10,11,5,7,0,9,6,2] [] [] t192946 = true := by
  decide +kernel
def t192945 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192945_ok : checkTreeNode 12 85 14 [1,3,0,10,11,5,7,0,9,6,2] [13] [] t192945 = true := by
  decide +kernel
def t192944 : CertTree := (.conflictDup 3 6 7 11)
theorem t192944_ok : checkTreeNode 12 85 14 [1,3,0,13,10,5,7,9,11,6,2] [] [] t192944 = true := by
  decide +kernel
def t192943 : CertTree := (.conflictDup 0 3 8 10)
theorem t192943_ok : checkTreeNode 12 85 14 [1,3,13,0,10,5,7,9,11,6,2] [] [] t192943 = true := by
  decide +kernel
def t192942 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t192942_ok : checkTreeNode 12 85 14 [1,3,0,0,10,5,7,9,11,6,2] [13] [] t192942 = true := by
  decide +kernel
def t192941 : CertTree := (.conflictDup 3 6 7 11)
theorem t192941_ok : checkTreeNode 12 85 14 [1,3,0,10,13,5,7,9,11,6,2] [] [] t192941 = true := by
  decide +kernel
def t192940 : CertTree := (.conflictDup 0 3 8 10)
theorem t192940_ok : checkTreeNode 12 85 14 [1,3,13,10,0,5,7,9,11,6,2] [] [] t192940 = true := by
  decide +kernel
def t192939 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192939_ok : checkTreeNode 12 85 14 [1,3,0,10,0,5,7,9,11,6,2] [13] [] t192939 = true := by
  decide +kernel
def t192938 : CertTree := (.conflictDup 3 5 6 8)
theorem t192938_ok : checkTreeNode 12 85 14 [1,3,0,11,9,5,7,13,10,6,2] [] [] t192938 = true := by
  decide +kernel
def t192937 : CertTree := (.conflictDup 1 3 8 10)
theorem t192937_ok : checkTreeNode 12 85 14 [1,3,13,11,9,5,7,0,10,6,2] [] [] t192937 = true := by
  decide +kernel
def t192936 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192936_ok : checkTreeNode 12 85 14 [1,3,0,11,9,5,7,0,10,6,2] [13] [] t192936 = true := by
  decide +kernel
def t192935 : CertTree := (.conflictDup 4 7 8 11)
theorem t192935_ok : checkTreeNode 12 85 14 [1,3,0,11,9,5,7,10,13,6,2] [] [] t192935 = true := by
  decide +kernel
def t192934 : CertTree := (.conflictDup 0 3 6 8)
theorem t192934_ok : checkTreeNode 12 85 14 [1,3,13,11,9,5,7,10,0,6,2] [] [] t192934 = true := by
  decide +kernel
def t192933 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192933_ok : checkTreeNode 12 85 14 [1,3,0,11,9,5,7,10,0,6,2] [13] [] t192933 = true := by
  decide +kernel
def t192932 : CertTree := (.conflictDup 4 7 8 11)
theorem t192932_ok : checkTreeNode 12 85 14 [1,3,0,10,9,5,7,11,13,6,2] [] [] t192932 = true := by
  decide +kernel
def t192931 : CertTree := (.conflictDup 2 4 5 8)
theorem t192931_ok : checkTreeNode 12 85 14 [1,3,13,10,9,5,7,11,0,6,2] [] [] t192931 = true := by
  decide +kernel
def t192930 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192930_ok : checkTreeNode 12 85 14 [1,3,0,10,9,5,7,11,0,6,2] [13] [] t192930 = true := by
  decide +kernel
def t192929 : CertTree := (.conflictDup 1 4 7 9)
theorem t192929_ok : checkTreeNode 12 85 14 [1,3,11,9,0,5,7,13,10,6,2] [] [] t192929 = true := by
  decide +kernel
def t192928 : CertTree := (.conflictDup 4 6 8 11)
theorem t192928_ok : checkTreeNode 12 85 14 [1,3,11,9,13,5,7,0,10,6,2] [] [] t192928 = true := by
  decide +kernel
def t192927 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t192927_ok : checkTreeNode 12 85 14 [1,3,11,9,0,5,7,0,10,6,2] [13] [] t192927 = true := by
  decide +kernel
def t192926 : CertTree := (.conflictDup 4 7 7 9)
theorem t192926_ok : checkTreeNode 12 85 14 [1,3,0,9,11,5,7,10,13,6,2] [] [] t192926 = true := by
  decide +kernel
def t192925 : CertTree := (.conflictDup 0 3 6 8)
theorem t192925_ok : checkTreeNode 12 85 14 [1,3,13,9,11,5,7,10,0,6,2] [] [] t192925 = true := by
  decide +kernel
def t192924 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192924_ok : checkTreeNode 12 85 14 [1,3,0,9,11,5,7,10,0,6,2] [13] [] t192924 = true := by
  decide +kernel
def t192923 : CertTree := (.conflictDup 1 4 7 9)
theorem t192923_ok : checkTreeNode 12 85 14 [1,3,11,9,0,5,7,10,13,6,2] [] [] t192923 = true := by
  decide +kernel
def t192922 : CertTree := (.conflictDup 3 5 5 8)
theorem t192922_ok : checkTreeNode 12 85 14 [1,3,11,9,13,5,7,10,0,6,2] [] [] t192922 = true := by
  decide +kernel
def t192921 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t192921_ok : checkTreeNode 12 85 14 [1,3,11,9,0,5,7,10,0,6,2] [13] [] t192921 = true := by
  decide +kernel
def t192920 : CertTree := (.conflictDup 3 5 8 10)
theorem t192920_ok : checkTreeNode 12 85 14 [1,3,0,9,10,5,7,11,13,6,2] [] [] t192920 = true := by
  decide +kernel
def t192919 : CertTree := (.conflictDup 2 4 4 7)
theorem t192919_ok : checkTreeNode 12 85 14 [1,3,13,9,10,5,7,11,0,6,2] [] [] t192919 = true := by
  decide +kernel
def t192918 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192918_ok : checkTreeNode 12 85 14 [1,3,0,9,10,5,7,11,0,6,2] [13] [] t192918 = true := by
  decide +kernel
def t192917 : CertTree := (.conflictDup 3 6 7 10)
theorem t192917_ok : checkTreeNode 12 85 14 [1,3,0,13,7,5,11,10,9,6,2] [] [] t192917 = true := by
  decide +kernel
def t192916 : CertTree := (.conflictDup 0 3 8 11)
theorem t192916_ok : checkTreeNode 12 85 14 [1,3,13,0,7,5,11,10,9,6,2] [] [] t192916 = true := by
  decide +kernel
def t192915 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t192915_ok : checkTreeNode 12 85 14 [1,3,0,0,7,5,11,10,9,6,2] [13] [] t192915 = true := by
  decide +kernel
def t192914 : CertTree := (.conflictDup 4 7 7 10)
theorem t192914_ok : checkTreeNode 12 85 14 [1,3,0,11,7,5,13,10,9,6,2] [] [] t192914 = true := by
  decide +kernel
def t192913 : CertTree := (.conflictDup 0 3 8 11)
theorem t192913_ok : checkTreeNode 12 85 14 [1,3,13,11,7,5,0,10,9,6,2] [] [] t192913 = true := by
  decide +kernel
def t192912 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t192912_ok : checkTreeNode 12 85 14 [1,3,0,11,7,5,0,10,9,6,2] [13] [] t192912 = true := by
  decide +kernel
def t192911 : CertTree := (.conflictDup 5 7 8 11)
theorem t192911_ok : checkTreeNode 12 85 14 [1,3,11,0,7,5,13,9,10,6,2] [] [] t192911 = true := by
  decide +kernel
def t192910 : CertTree := (.conflictDup 1 4 7 11)
theorem t192910_ok : checkTreeNode 12 85 14 [1,3,11,13,7,5,0,9,10,6,2] [] [] t192910 = true := by
  decide +kernel
def t192909 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t192909_ok : checkTreeNode 12 85 14 [1,3,11,0,7,5,0,9,10,6,2] [13] [] t192909 = true := by
  decide +kernel
def t192908 : CertTree := (.conflictDup 6 8 8 10)
theorem t192908_ok : checkTreeNode 12 85 14 [1,3,0,11,7,5,10,9,13,6,2] [] [] t192908 = true := by
  decide +kernel
def t192907 : CertTree := (.conflictDup 2 4 5 8)
theorem t192907_ok : checkTreeNode 12 85 14 [1,3,13,11,7,5,10,9,0,6,2] [] [] t192907 = true := by
  decide +kernel
def t192906 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192906_ok : checkTreeNode 12 85 14 [1,3,0,11,7,5,10,9,0,6,2] [13] [] t192906 = true := by
  decide +kernel
def t192905 : CertTree := (.conflictDup 3 6 7 9)
theorem t192905_ok : checkTreeNode 12 85 14 [1,3,0,10,7,5,11,9,13,6,2] [] [] t192905 = true := by
  decide +kernel
def t192904 : CertTree := (.conflictDup 1 3 5 7)
theorem t192904_ok : checkTreeNode 12 85 14 [1,3,13,10,7,5,11,9,0,6,2] [] [] t192904 = true := by
  decide +kernel
def t192903 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192903_ok : checkTreeNode 12 85 14 [1,3,0,10,7,5,11,9,0,6,2] [13] [] t192903 = true := by
  decide +kernel
def t192902 : CertTree := (.conflictDup 2 4 8 11)
theorem t192902_ok : checkTreeNode 12 85 14 [1,3,11,10,7,5,0,9,13,6,2] [] [] t192902 = true := by
  decide +kernel
def t192901 : CertTree := (.conflictDup 3 6 6 8)
theorem t192901_ok : checkTreeNode 12 85 14 [1,3,11,10,7,5,13,9,0,6,2] [] [] t192901 = true := by
  decide +kernel
def t192900 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t192900_ok : checkTreeNode 12 85 14 [1,3,11,10,7,5,0,9,0,6,2] [13] [] t192900 = true := by
  decide +kernel
def t192899 : CertTree := (.conflictDup 4 7 8 11)
theorem t192899_ok : checkTreeNode 12 85 14 [1,3,0,11,7,5,9,10,13,6,2] [] [] t192899 = true := by
  decide +kernel
def t192898 : CertTree := (.conflictDup 2 4 5 8)
theorem t192898_ok : checkTreeNode 12 85 14 [1,3,13,11,7,5,9,10,0,6,2] [] [] t192898 = true := by
  decide +kernel
def t192897 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192897_ok : checkTreeNode 12 85 14 [1,3,0,11,7,5,9,10,0,6,2] [13] [] t192897 = true := by
  decide +kernel
def t192896 : CertTree := (.conflictDup 4 7 8 11)
theorem t192896_ok : checkTreeNode 12 85 14 [1,3,0,10,7,5,9,11,13,6,2] [] [] t192896 = true := by
  decide +kernel
def t192895 : CertTree := (.conflictDup 0 3 3 5)
theorem t192895_ok : checkTreeNode 12 85 14 [1,3,13,10,7,5,9,11,0,6,2] [] [] t192895 = true := by
  decide +kernel
def t192894 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192894_ok : checkTreeNode 12 85 14 [1,3,0,10,7,5,9,11,0,6,2] [13] [] t192894 = true := by
  decide +kernel
def t192893 : CertTree := (.conflictDup 3 6 8 11)
theorem t192893_ok : checkTreeNode 12 85 14 [1,3,11,9,7,5,0,10,13,6,2] [] [] t192893 = true := by
  decide +kernel
def t192892 : CertTree := (.conflictDup 1 4 6 8)
theorem t192892_ok : checkTreeNode 12 85 14 [1,3,11,9,7,5,13,10,0,6,2] [] [] t192892 = true := by
  decide +kernel
def t192891 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t192891_ok : checkTreeNode 12 85 14 [1,3,11,9,7,5,0,10,0,6,2] [13] [] t192891 = true := by
  decide +kernel
def t192890 : CertTree := (.branch false t204288 [(2,t204289)])
theorem t192890_ok : checkTreeNode 12 85 14 [1,3,0,9,7,5,10,13,11,6,2] [] [] t192890 = true := by
  dsimp only [t192890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204288_ok,t204289_ok]
  decide +kernel
def t192889 : CertTree := (.conflictDup 0 3 8 10)
theorem t192889_ok : checkTreeNode 12 85 14 [1,3,13,9,7,5,10,0,11,6,2] [] [] t192889 = true := by
  decide +kernel
def t192888 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192888_ok : checkTreeNode 12 85 14 [1,3,0,9,7,5,10,0,11,6,2] [13] [] t192888 = true := by
  decide +kernel
def t192887 : CertTree := (.conflictDup 1 3 8 10)
theorem t192887_ok : checkTreeNode 12 85 14 [1,3,13,7,12,5,9,11,10,6,2] [] [] t192887 = true := by
  decide +kernel
def t192886 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t192886_ok : checkTreeNode 12 85 14 [1,3,0,7,12,5,9,11,10,6,2] [13] [] t192886 = true := by
  decide +kernel
def t169610 : CertTree := (.branch false t192948 [(2,t192949),(4,t192950)])
theorem t169610_ok : checkTreeNode 12 85 13 [1,3,0,10,0,5,7,11,9,6,2] [] [] t169610 = true := by
  dsimp only [t169610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192948_ok,t192949_ok,t192950_ok]
  decide +kernel
def t169609 : CertTree := (.branch false t192945 [(2,t192946),(7,t192947)])
theorem t169609_ok : checkTreeNode 12 85 13 [1,3,0,10,11,5,7,0,9,6,2] [] [] t169609 = true := by
  dsimp only [t169609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192945_ok,t192946_ok,t192947_ok]
  decide +kernel
def t169608 : CertTree := (.branch false t192942 [(2,t192943),(3,t192944)])
theorem t169608_ok : checkTreeNode 12 85 13 [1,3,0,0,10,5,7,9,11,6,2] [] [] t169608 = true := by
  dsimp only [t169608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192942_ok,t192943_ok,t192944_ok]
  decide +kernel
def t169607 : CertTree := (.branch false t192939 [(2,t192940),(4,t192941)])
theorem t169607_ok : checkTreeNode 12 85 13 [1,3,0,10,0,5,7,9,11,6,2] [] [] t169607 = true := by
  dsimp only [t169607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192939_ok,t192940_ok,t192941_ok]
  decide +kernel
def t169606 : CertTree := (.branch false t192936 [(2,t192937),(7,t192938)])
theorem t169606_ok : checkTreeNode 12 85 13 [1,3,0,11,9,5,7,0,10,6,2] [] [] t169606 = true := by
  dsimp only [t169606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192936_ok,t192937_ok,t192938_ok]
  decide +kernel
def t169605 : CertTree := (.branch false t192933 [(2,t192934),(8,t192935)])
theorem t169605_ok : checkTreeNode 12 85 13 [1,3,0,11,9,5,7,10,0,6,2] [] [] t169605 = true := by
  dsimp only [t169605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192933_ok,t192934_ok,t192935_ok]
  decide +kernel
def t169604 : CertTree := (.branch false t192930 [(2,t192931),(8,t192932)])
theorem t169604_ok : checkTreeNode 12 85 13 [1,3,0,10,9,5,7,11,0,6,2] [] [] t169604 = true := by
  dsimp only [t169604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192930_ok,t192931_ok,t192932_ok]
  decide +kernel
def t169603 : CertTree := (.branch false t192927 [(4,t192928),(7,t192929)])
theorem t169603_ok : checkTreeNode 12 85 13 [1,3,11,9,0,5,7,0,10,6,2] [] [] t169603 = true := by
  dsimp only [t169603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192927_ok,t192928_ok,t192929_ok]
  decide +kernel
def t169602 : CertTree := (.branch false t192924 [(2,t192925),(8,t192926)])
theorem t169602_ok : checkTreeNode 12 85 13 [1,3,0,9,11,5,7,10,0,6,2] [] [] t169602 = true := by
  dsimp only [t169602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192924_ok,t192925_ok,t192926_ok]
  decide +kernel
def t169601 : CertTree := (.branch false t192921 [(4,t192922),(8,t192923)])
theorem t169601_ok : checkTreeNode 12 85 13 [1,3,11,9,0,5,7,10,0,6,2] [] [] t169601 = true := by
  dsimp only [t169601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192921_ok,t192922_ok,t192923_ok]
  decide +kernel
def t169600 : CertTree := (.branch false t192918 [(2,t192919),(8,t192920)])
theorem t169600_ok : checkTreeNode 12 85 13 [1,3,0,9,10,5,7,11,0,6,2] [] [] t169600 = true := by
  dsimp only [t169600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192918_ok,t192919_ok,t192920_ok]
  decide +kernel
def t169599 : CertTree := (.branch false t192915 [(2,t192916),(3,t192917)])
theorem t169599_ok : checkTreeNode 12 85 13 [1,3,0,0,7,5,11,10,9,6,2] [] [] t169599 = true := by
  dsimp only [t169599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192915_ok,t192916_ok,t192917_ok]
  decide +kernel
def t169598 : CertTree := (.branch false t192912 [(2,t192913),(6,t192914)])
theorem t169598_ok : checkTreeNode 12 85 13 [1,3,0,11,7,5,0,10,9,6,2] [] [] t169598 = true := by
  dsimp only [t169598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192912_ok,t192913_ok,t192914_ok]
  decide +kernel
def t169597 : CertTree := (.branch false t192909 [(3,t192910),(6,t192911)])
theorem t169597_ok : checkTreeNode 12 85 13 [1,3,11,0,7,5,0,9,10,6,2] [] [] t169597 = true := by
  dsimp only [t169597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192909_ok,t192910_ok,t192911_ok]
  decide +kernel
def t169596 : CertTree := (.branch false t192906 [(2,t192907),(8,t192908)])
theorem t169596_ok : checkTreeNode 12 85 13 [1,3,0,11,7,5,10,9,0,6,2] [] [] t169596 = true := by
  dsimp only [t169596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192906_ok,t192907_ok,t192908_ok]
  decide +kernel
def t169595 : CertTree := (.branch false t192903 [(2,t192904),(8,t192905)])
theorem t169595_ok : checkTreeNode 12 85 13 [1,3,0,10,7,5,11,9,0,6,2] [] [] t169595 = true := by
  dsimp only [t169595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192903_ok,t192904_ok,t192905_ok]
  decide +kernel
def t169594 : CertTree := (.branch false t192900 [(6,t192901),(8,t192902)])
theorem t169594_ok : checkTreeNode 12 85 13 [1,3,11,10,7,5,0,9,0,6,2] [] [] t169594 = true := by
  dsimp only [t169594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192900_ok,t192901_ok,t192902_ok]
  decide +kernel
def t169593 : CertTree := (.branch false t192897 [(2,t192898),(8,t192899)])
theorem t169593_ok : checkTreeNode 12 85 13 [1,3,0,11,7,5,9,10,0,6,2] [] [] t169593 = true := by
  dsimp only [t169593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192897_ok,t192898_ok,t192899_ok]
  decide +kernel
def t169592 : CertTree := (.branch false t192894 [(2,t192895),(8,t192896)])
theorem t169592_ok : checkTreeNode 12 85 13 [1,3,0,10,7,5,9,11,0,6,2] [] [] t169592 = true := by
  dsimp only [t169592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192894_ok,t192895_ok,t192896_ok]
  decide +kernel
def t169591 : CertTree := (.branch false t192891 [(6,t192892),(8,t192893)])
theorem t169591_ok : checkTreeNode 12 85 13 [1,3,11,9,7,5,0,10,0,6,2] [] [] t169591 = true := by
  dsimp only [t169591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192891_ok,t192892_ok,t192893_ok]
  decide +kernel
def t169590 : CertTree := (.branch false t192888 [(2,t192889),(7,t192890)])
theorem t169590_ok : checkTreeNode 12 85 13 [1,3,0,9,7,5,10,0,11,6,2] [] [] t169590 = true := by
  dsimp only [t169590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192888_ok,t192889_ok,t192890_ok]
  decide +kernel
def t169589 : CertTree := (.conflictDup 4 6 8 11)
theorem t169589_ok : checkTreeNode 12 85 13 [1,3,0,7,12,5,11,10,9,6,2] [] [] t169589 = true := by
  decide +kernel
def t169588 : CertTree := (.conflictDup 1 3 8 10)
theorem t169588_ok : checkTreeNode 12 85 13 [1,3,12,7,0,5,11,10,9,6,2] [] [] t169588 = true := by
  decide +kernel
def t169587 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169587_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,11,10,9,6,2] [12] [] t169587 = true := by
  decide +kernel
def t169586 : CertTree := (.conflictDup 5 7 8 11)
theorem t169586_ok : checkTreeNode 12 85 13 [1,3,0,7,11,5,12,10,9,6,2] [] [] t169586 = true := by
  decide +kernel
def t169585 : CertTree := (.conflictDup 1 3 8 10)
theorem t169585_ok : checkTreeNode 12 85 13 [1,3,12,7,11,5,0,10,9,6,2] [] [] t169585 = true := by
  decide +kernel
def t169584 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169584_ok : checkTreeNode 12 85 13 [1,3,0,7,11,5,0,10,9,6,2] [12] [] t169584 = true := by
  decide +kernel
def t169583 : CertTree := (.conflictDup 3 5 8 10)
theorem t169583_ok : checkTreeNode 12 85 13 [1,3,0,7,11,5,10,9,12,6,2] [] [] t169583 = true := by
  decide +kernel
def t169582 : CertTree := (.conflictDup 2 4 6 8)
theorem t169582_ok : checkTreeNode 12 85 13 [1,3,12,7,11,5,10,9,0,6,2] [] [] t169582 = true := by
  decide +kernel
def t169581 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169581_ok : checkTreeNode 12 85 13 [1,3,0,7,11,5,10,9,0,6,2] [12] [] t169581 = true := by
  decide +kernel
def t169580 : CertTree := (.conflictDup 6 8 8 11)
theorem t169580_ok : checkTreeNode 12 85 13 [1,3,0,7,10,5,11,9,12,6,2] [] [] t169580 = true := by
  decide +kernel
def t169579 : CertTree := (.conflictDup 0 3 5 7)
theorem t169579_ok : checkTreeNode 12 85 13 [1,3,12,7,10,5,11,9,0,6,2] [] [] t169579 = true := by
  decide +kernel
def t169578 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169578_ok : checkTreeNode 12 85 13 [1,3,0,7,10,5,11,9,0,6,2] [12] [] t169578 = true := by
  decide +kernel
def t169577 : CertTree := (.conflictDup 1 4 8 11)
theorem t169577_ok : checkTreeNode 12 85 13 [1,3,10,7,11,5,0,9,12,6,2] [] [] t169577 = true := by
  decide +kernel
def t169576 : CertTree := (.conflictDup 0 4 6 8)
theorem t169576_ok : checkTreeNode 12 85 13 [1,3,10,7,11,5,12,9,0,6,2] [] [] t169576 = true := by
  decide +kernel
def t169575 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t169575_ok : checkTreeNode 12 85 13 [1,3,10,7,11,5,0,9,0,6,2] [12] [] t169575 = true := by
  decide +kernel
def t169574 : CertTree := (.branch false t192886 [(2,t192887)])
theorem t169574_ok : checkTreeNode 12 85 13 [1,3,0,7,12,5,9,11,10,6,2] [] [] t169574 = true := by
  dsimp only [t169574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192886_ok,t192887_ok]
  decide +kernel
def t169573 : CertTree := (.conflictDup 0 3 8 10)
theorem t169573_ok : checkTreeNode 12 85 13 [1,3,12,7,0,5,9,11,10,6,2] [] [] t169573 = true := by
  decide +kernel
def t169572 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169572_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,9,11,10,6,2] [12] [] t169572 = true := by
  decide +kernel
def t169571 : CertTree := (.conflictDup 3 5 8 10)
theorem t169571_ok : checkTreeNode 12 85 13 [1,3,0,7,11,5,9,10,12,6,2] [] [] t169571 = true := by
  decide +kernel
def t169570 : CertTree := (.conflictDup 2 4 6 8)
theorem t169570_ok : checkTreeNode 12 85 13 [1,3,12,7,11,5,9,10,0,6,2] [] [] t169570 = true := by
  decide +kernel
def t169569 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169569_ok : checkTreeNode 12 85 13 [1,3,0,7,11,5,9,10,0,6,2] [12] [] t169569 = true := by
  decide +kernel
def t169568 : CertTree := (.conflictDup 6 8 8 11)
theorem t169568_ok : checkTreeNode 12 85 13 [1,3,0,7,10,5,9,11,12,6,2] [] [] t169568 = true := by
  decide +kernel
def t169567 : CertTree := (.conflictDup 1 3 4 6)
theorem t169567_ok : checkTreeNode 12 85 13 [1,3,12,7,10,5,9,11,0,6,2] [] [] t169567 = true := by
  decide +kernel
def t169566 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169566_ok : checkTreeNode 12 85 13 [1,3,0,7,10,5,9,11,0,6,2] [12] [] t169566 = true := by
  decide +kernel
def t169565 : CertTree := (.conflictDup 3 7 7 11)
theorem t169565_ok : checkTreeNode 12 85 13 [1,3,0,7,9,5,10,12,11,6,2] [] [] t169565 = true := by
  decide +kernel
def t169564 : CertTree := (.conflictDup 2 4 8 11)
theorem t169564_ok : checkTreeNode 12 85 13 [1,3,12,7,9,5,10,0,11,6,2] [] [] t169564 = true := by
  decide +kernel
def t169563 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169563_ok : checkTreeNode 12 85 13 [1,3,0,7,9,5,10,0,11,6,2] [12] [] t169563 = true := by
  decide +kernel
def t134359 : CertTree := (.advance 5 7 t169610)
theorem t134359_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,7,11,9,6,2] [] [] t134359 = true := by
  dsimp only [t134359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169610_ok]
  decide +kernel
def t134358 : CertTree := (.advance 5 7 t169609)
theorem t134358_ok : checkTreeNode 12 85 12 [1,3,0,10,11,5,7,0,9,6,2] [] [] t134358 = true := by
  dsimp only [t134358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169609_ok]
  decide +kernel
def t134357 : CertTree := (.conflictDup 0 3 8 10)
theorem t134357_ok : checkTreeNode 12 85 12 [1,3,11,10,0,5,7,0,9,6,2] [] [] t134357 = true := by
  decide +kernel
def t134356 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134356_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,7,0,9,6,2] [11] [] t134356 = true := by
  decide +kernel
def t134355 : CertTree := (.advance 5 7 t169608)
theorem t134355_ok : checkTreeNode 12 85 12 [1,3,0,0,10,5,7,9,11,6,2] [] [] t134355 = true := by
  dsimp only [t134355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169608_ok]
  decide +kernel
def t134354 : CertTree := (.conflictDup 3 5 5 8)
theorem t134354_ok : checkTreeNode 12 85 12 [1,3,0,11,10,5,7,9,0,6,2] [] [] t134354 = true := by
  decide +kernel
def t134353 : CertTree := (.conflictDup 0 3 4 6)
theorem t134353_ok : checkTreeNode 12 85 12 [1,3,11,0,10,5,7,9,0,6,2] [] [] t134353 = true := by
  decide +kernel
def t134352 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134352_ok : checkTreeNode 12 85 12 [1,3,0,0,10,5,7,9,0,6,2] [11] [] t134352 = true := by
  decide +kernel
def t134351 : CertTree := (.advance 5 7 t169607)
theorem t134351_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,7,9,11,6,2] [] [] t134351 = true := by
  dsimp only [t134351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169607_ok]
  decide +kernel
def t134350 : CertTree := (.conflictDup 4 6 6 8)
theorem t134350_ok : checkTreeNode 12 85 12 [1,3,0,10,11,5,7,9,0,6,2] [] [] t134350 = true := by
  decide +kernel
def t134349 : CertTree := (.conflictDup 2 4 5 8)
theorem t134349_ok : checkTreeNode 12 85 12 [1,3,11,10,0,5,7,9,0,6,2] [] [] t134349 = true := by
  decide +kernel
def t134348 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134348_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,7,9,0,6,2] [11] [] t134348 = true := by
  decide +kernel
def t134347 : CertTree := (.conflictDup 6 8 8 11)
theorem t134347_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,7,11,10,6,2] [] [] t134347 = true := by
  decide +kernel
def t134346 : CertTree := (.advance 5 7 t169606)
theorem t134346_ok : checkTreeNode 12 85 12 [1,3,0,11,9,5,7,0,10,6,2] [] [] t134346 = true := by
  dsimp only [t134346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169606_ok]
  decide +kernel
def t134345 : CertTree := (.conflictDup 1 3 4 6)
theorem t134345_ok : checkTreeNode 12 85 12 [1,3,11,0,9,5,7,0,10,6,2] [] [] t134345 = true := by
  decide +kernel
def t134344 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t134344_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,7,0,10,6,2] [11] [] t134344 = true := by
  decide +kernel
def t134343 : CertTree := (.conflictDup 6 8 8 10)
theorem t134343_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,7,10,11,6,2] [] [] t134343 = true := by
  decide +kernel
def t134342 : CertTree := (.advance 5 7 t169605)
theorem t134342_ok : checkTreeNode 12 85 12 [1,3,0,11,9,5,7,10,0,6,2] [] [] t134342 = true := by
  dsimp only [t134342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169605_ok]
  decide +kernel
def t134341 : CertTree := (.conflictDup 1 3 4 6)
theorem t134341_ok : checkTreeNode 12 85 12 [1,3,11,0,9,5,7,10,0,6,2] [] [] t134341 = true := by
  decide +kernel
def t134340 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134340_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,7,10,0,6,2] [11] [] t134340 = true := by
  decide +kernel
def t134339 : CertTree := (.conflictDup 3 5 8 11)
theorem t134339_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,7,0,11,6,2] [] [] t134339 = true := by
  decide +kernel
def t134338 : CertTree := (.advance 5 7 t169604)
theorem t134338_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,7,11,0,6,2] [] [] t134338 = true := by
  dsimp only [t134338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169604_ok]
  decide +kernel
def t134337 : CertTree := (.conflictDup 2 4 4 7)
theorem t134337_ok : checkTreeNode 12 85 12 [1,3,11,10,9,5,7,0,0,6,2] [] [] t134337 = true := by
  decide +kernel
def t134336 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134336_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,7,0,0,6,2] [11] [] t134336 = true := by
  decide +kernel
def t134335 : CertTree := (.conflictDup 6 8 8 11)
theorem t134335_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,7,11,10,6,2] [] [] t134335 = true := by
  decide +kernel
def t134334 : CertTree := (.conflictDup 4 6 8 10)
theorem t134334_ok : checkTreeNode 12 85 12 [1,3,0,9,11,5,7,0,10,6,2] [] [] t134334 = true := by
  decide +kernel
def t134333 : CertTree := (.advance 5 7 t169603)
theorem t134333_ok : checkTreeNode 12 85 12 [1,3,11,9,0,5,7,0,10,6,2] [] [] t134333 = true := by
  dsimp only [t134333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169603_ok]
  decide +kernel
def t134332 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134332_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,7,0,10,6,2] [11] [] t134332 = true := by
  decide +kernel
def t134331 : CertTree := (.conflictDup 6 8 8 10)
theorem t134331_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,7,10,11,6,2] [] [] t134331 = true := by
  decide +kernel
def t134330 : CertTree := (.advance 5 7 t169602)
theorem t134330_ok : checkTreeNode 12 85 12 [1,3,0,9,11,5,7,10,0,6,2] [] [] t134330 = true := by
  dsimp only [t134330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169602_ok]
  decide +kernel
def t134329 : CertTree := (.advance 5 7 t169601)
theorem t134329_ok : checkTreeNode 12 85 12 [1,3,11,9,0,5,7,10,0,6,2] [] [] t134329 = true := by
  dsimp only [t134329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169601_ok]
  decide +kernel
def t134328 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134328_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,7,10,0,6,2] [11] [] t134328 = true := by
  decide +kernel
def t134327 : CertTree := (.conflictDup 3 5 8 11)
theorem t134327_ok : checkTreeNode 12 85 12 [1,3,0,9,10,5,7,0,11,6,2] [] [] t134327 = true := by
  decide +kernel
def t134326 : CertTree := (.advance 5 7 t169600)
theorem t134326_ok : checkTreeNode 12 85 12 [1,3,0,9,10,5,7,11,0,6,2] [] [] t134326 = true := by
  dsimp only [t134326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169600_ok]
  decide +kernel
def t134325 : CertTree := (.conflictDup 0 3 4 6)
theorem t134325_ok : checkTreeNode 12 85 12 [1,3,11,9,10,5,7,0,0,6,2] [] [] t134325 = true := by
  decide +kernel
def t134324 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134324_ok : checkTreeNode 12 85 12 [1,3,0,9,10,5,7,0,0,6,2] [11] [] t134324 = true := by
  decide +kernel
def t134323 : CertTree := (.advance 4 6 t169599)
theorem t134323_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,11,10,9,6,2] [] [] t134323 = true := by
  dsimp only [t134323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169599_ok]
  decide +kernel
def t134322 : CertTree := (.advance 4 6 t169598)
theorem t134322_ok : checkTreeNode 12 85 12 [1,3,0,11,7,5,0,10,9,6,2] [] [] t134322 = true := by
  dsimp only [t134322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169598_ok]
  decide +kernel
def t134321 : CertTree := (.conflictDup 0 3 8 10)
theorem t134321_ok : checkTreeNode 12 85 12 [1,3,11,0,7,5,0,10,9,6,2] [] [] t134321 = true := by
  decide +kernel
def t134320 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134320_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,0,10,9,6,2] [11] [] t134320 = true := by
  decide +kernel
def t134319 : CertTree := (.conflictDup 5 7 8 10)
theorem t134319_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,11,9,10,6,2] [] [] t134319 = true := by
  decide +kernel
def t134318 : CertTree := (.conflictDup 3 5 8 11)
theorem t134318_ok : checkTreeNode 12 85 12 [1,3,0,11,7,5,0,9,10,6,2] [] [] t134318 = true := by
  decide +kernel
def t134317 : CertTree := (.advance 4 6 t169597)
theorem t134317_ok : checkTreeNode 12 85 12 [1,3,11,0,7,5,0,9,10,6,2] [] [] t134317 = true := by
  dsimp only [t134317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169597_ok]
  decide +kernel
def t134316 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134316_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,0,9,10,6,2] [11] [] t134316 = true := by
  decide +kernel
def t134315 : CertTree := (.conflictDup 6 8 8 11)
theorem t134315_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,10,9,11,6,2] [] [] t134315 = true := by
  decide +kernel
def t134314 : CertTree := (.advance 4 6 t169596)
theorem t134314_ok : checkTreeNode 12 85 12 [1,3,0,11,7,5,10,9,0,6,2] [] [] t134314 = true := by
  dsimp only [t134314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169596_ok]
  decide +kernel
def t134313 : CertTree := (.conflictDup 0 3 5 7)
theorem t134313_ok : checkTreeNode 12 85 12 [1,3,11,0,7,5,10,9,0,6,2] [] [] t134313 = true := by
  decide +kernel
def t134312 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134312_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,10,9,0,6,2] [11] [] t134312 = true := by
  decide +kernel
def t134311 : CertTree := (.conflictDup 3 5 8 10)
theorem t134311_ok : checkTreeNode 12 85 12 [1,3,0,10,7,5,0,9,11,6,2] [] [] t134311 = true := by
  decide +kernel
def t134310 : CertTree := (.advance 4 6 t169595)
theorem t134310_ok : checkTreeNode 12 85 12 [1,3,0,10,7,5,11,9,0,6,2] [] [] t134310 = true := by
  dsimp only [t134310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169595_ok]
  decide +kernel
def t134309 : CertTree := (.advance 4 6 t169594)
theorem t134309_ok : checkTreeNode 12 85 12 [1,3,11,10,7,5,0,9,0,6,2] [] [] t134309 = true := by
  dsimp only [t134309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169594_ok]
  decide +kernel
def t134308 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134308_ok : checkTreeNode 12 85 12 [1,3,0,10,7,5,0,9,0,6,2] [11] [] t134308 = true := by
  decide +kernel
def t134307 : CertTree := (.conflictDup 4 7 7 9)
theorem t134307_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,9,11,10,6,2] [] [] t134307 = true := by
  decide +kernel
def t134306 : CertTree := (.conflictDup 3 5 8 11)
theorem t134306_ok : checkTreeNode 12 85 12 [1,3,0,11,7,5,9,0,10,6,2] [] [] t134306 = true := by
  decide +kernel
def t134305 : CertTree := (.conflictDup 1 3 5 7)
theorem t134305_ok : checkTreeNode 12 85 12 [1,3,11,0,7,5,9,0,10,6,2] [] [] t134305 = true := by
  decide +kernel
def t134304 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t134304_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,9,0,10,6,2] [11] [] t134304 = true := by
  decide +kernel
def t134303 : CertTree := (.conflictDup 6 8 8 11)
theorem t134303_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,9,10,11,6,2] [] [] t134303 = true := by
  decide +kernel
def t134302 : CertTree := (.advance 4 6 t169593)
theorem t134302_ok : checkTreeNode 12 85 12 [1,3,0,11,7,5,9,10,0,6,2] [] [] t134302 = true := by
  dsimp only [t134302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169593_ok]
  decide +kernel
def t134301 : CertTree := (.conflictDup 1 3 5 7)
theorem t134301_ok : checkTreeNode 12 85 12 [1,3,11,0,7,5,9,10,0,6,2] [] [] t134301 = true := by
  decide +kernel
def t134300 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134300_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,9,10,0,6,2] [11] [] t134300 = true := by
  decide +kernel
def t134299 : CertTree := (.conflictDup 3 5 8 10)
theorem t134299_ok : checkTreeNode 12 85 12 [1,3,0,10,7,5,9,0,11,6,2] [] [] t134299 = true := by
  decide +kernel
def t134298 : CertTree := (.advance 4 6 t169592)
theorem t134298_ok : checkTreeNode 12 85 12 [1,3,0,10,7,5,9,11,0,6,2] [] [] t134298 = true := by
  dsimp only [t134298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169592_ok]
  decide +kernel
def t134297 : CertTree := (.conflictDup 1 3 5 7)
theorem t134297_ok : checkTreeNode 12 85 12 [1,3,11,10,7,5,9,0,0,6,2] [] [] t134297 = true := by
  decide +kernel
def t134296 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134296_ok : checkTreeNode 12 85 12 [1,3,0,10,7,5,9,0,0,6,2] [11] [] t134296 = true := by
  decide +kernel
def t134295 : CertTree := (.conflictDup 3 6 7 9)
theorem t134295_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,0,10,11,6,2] [] [] t134295 = true := by
  decide +kernel
def t134294 : CertTree := (.conflictDup 3 6 6 8)
theorem t134294_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,11,10,0,6,2] [] [] t134294 = true := by
  decide +kernel
def t134293 : CertTree := (.advance 4 6 t169591)
theorem t134293_ok : checkTreeNode 12 85 12 [1,3,11,9,7,5,0,10,0,6,2] [] [] t134293 = true := by
  dsimp only [t134293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169591_ok]
  decide +kernel
def t134292 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134292_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,0,10,0,6,2] [11] [] t134292 = true := by
  decide +kernel
def t134291 : CertTree := (.advance 4 6 t169590)
theorem t134291_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,10,0,11,6,2] [] [] t134291 = true := by
  dsimp only [t134291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169590_ok]
  decide +kernel
def t134290 : CertTree := (.conflictDup 3 6 6 8)
theorem t134290_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,10,11,0,6,2] [] [] t134290 = true := by
  decide +kernel
def t134289 : CertTree := (.conflictDup 0 3 5 7)
theorem t134289_ok : checkTreeNode 12 85 12 [1,3,11,9,7,5,10,0,0,6,2] [] [] t134289 = true := by
  decide +kernel
def t134288 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134288_ok : checkTreeNode 12 85 12 [1,3,0,9,7,5,10,0,0,6,2] [11] [] t134288 = true := by
  decide +kernel
def t134287 : CertTree := (.branch false t169587 [(2,t169588),(4,t169589)])
theorem t134287_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,11,10,9,6,2] [] [] t134287 = true := by
  dsimp only [t134287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169587_ok,t169588_ok,t169589_ok]
  decide +kernel
def t134286 : CertTree := (.branch false t169584 [(2,t169585),(6,t169586)])
theorem t134286_ok : checkTreeNode 12 85 12 [1,3,0,7,11,5,0,10,9,6,2] [] [] t134286 = true := by
  dsimp only [t134286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169584_ok,t169585_ok,t169586_ok]
  decide +kernel
def t134285 : CertTree := (.conflictDup 0 3 8 10)
theorem t134285_ok : checkTreeNode 12 85 12 [1,3,11,7,0,5,0,10,9,6,2] [] [] t134285 = true := by
  decide +kernel
def t134284 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134284_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,0,10,9,6,2] [11] [] t134284 = true := by
  decide +kernel
def t134283 : CertTree := (.conflictDup 5 7 8 10)
theorem t134283_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,11,9,10,6,2] [] [] t134283 = true := by
  decide +kernel
def t134282 : CertTree := (.conflictDup 3 5 8 11)
theorem t134282_ok : checkTreeNode 12 85 12 [1,3,0,7,11,5,0,9,10,6,2] [] [] t134282 = true := by
  decide +kernel
def t134281 : CertTree := (.conflictDup 2 4 8 11)
theorem t134281_ok : checkTreeNode 12 85 12 [1,3,11,7,0,5,0,9,10,6,2] [] [] t134281 = true := by
  decide +kernel
def t134280 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134280_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,0,9,10,6,2] [11] [] t134280 = true := by
  decide +kernel
def t134279 : CertTree := (.conflictDup 6 8 8 11)
theorem t134279_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,10,9,11,6,2] [] [] t134279 = true := by
  decide +kernel
def t134278 : CertTree := (.branch false t169581 [(2,t169582),(8,t169583)])
theorem t134278_ok : checkTreeNode 12 85 12 [1,3,0,7,11,5,10,9,0,6,2] [] [] t134278 = true := by
  dsimp only [t134278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169581_ok,t169582_ok,t169583_ok]
  decide +kernel
def t134277 : CertTree := (.conflictDup 0 3 5 7)
theorem t134277_ok : checkTreeNode 12 85 12 [1,3,11,7,0,5,10,9,0,6,2] [] [] t134277 = true := by
  decide +kernel
def t134276 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134276_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,10,9,0,6,2] [11] [] t134276 = true := by
  decide +kernel
def t134275 : CertTree := (.conflictDup 3 5 8 10)
theorem t134275_ok : checkTreeNode 12 85 12 [1,3,0,7,10,5,0,9,11,6,2] [] [] t134275 = true := by
  decide +kernel
def t134274 : CertTree := (.branch false t169578 [(2,t169579),(8,t169580)])
theorem t134274_ok : checkTreeNode 12 85 12 [1,3,0,7,10,5,11,9,0,6,2] [] [] t134274 = true := by
  dsimp only [t134274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169578_ok,t169579_ok,t169580_ok]
  decide +kernel
def t134273 : CertTree := (.conflictDup 0 3 4 6)
theorem t134273_ok : checkTreeNode 12 85 12 [1,3,11,7,10,5,0,9,0,6,2] [] [] t134273 = true := by
  decide +kernel
def t134272 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134272_ok : checkTreeNode 12 85 12 [1,3,0,7,10,5,0,9,0,6,2] [11] [] t134272 = true := by
  decide +kernel
def t134271 : CertTree := (.conflictDup 2 4 8 10)
theorem t134271_ok : checkTreeNode 12 85 12 [1,3,10,7,0,5,0,9,11,6,2] [] [] t134271 = true := by
  decide +kernel
def t134270 : CertTree := (.conflictDup 1 4 6 8)
theorem t134270_ok : checkTreeNode 12 85 12 [1,3,10,7,0,5,11,9,0,6,2] [] [] t134270 = true := by
  decide +kernel
def t134269 : CertTree := (.branch false t169575 [(6,t169576),(8,t169577)])
theorem t134269_ok : checkTreeNode 12 85 12 [1,3,10,7,11,5,0,9,0,6,2] [] [] t134269 = true := by
  dsimp only [t134269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169575_ok,t169576_ok,t169577_ok]
  decide +kernel
def t134268 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t134268_ok : checkTreeNode 12 85 12 [1,3,10,7,0,5,0,9,0,6,2] [11] [] t134268 = true := by
  decide +kernel
def t134267 : CertTree := (.branch false t169572 [(2,t169573),(4,t169574)])
theorem t134267_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,9,11,10,6,2] [] [] t134267 = true := by
  dsimp only [t134267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169572_ok,t169573_ok,t169574_ok]
  decide +kernel
def t134266 : CertTree := (.conflictDup 3 5 8 11)
theorem t134266_ok : checkTreeNode 12 85 12 [1,3,0,7,11,5,9,0,10,6,2] [] [] t134266 = true := by
  decide +kernel
def t134265 : CertTree := (.conflictDup 2 4 8 11)
theorem t134265_ok : checkTreeNode 12 85 12 [1,3,11,7,0,5,9,0,10,6,2] [] [] t134265 = true := by
  decide +kernel
def t134264 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134264_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,9,0,10,6,2] [11] [] t134264 = true := by
  decide +kernel
def t134263 : CertTree := (.conflictDup 6 8 8 11)
theorem t134263_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,9,10,11,6,2] [] [] t134263 = true := by
  decide +kernel
def t134262 : CertTree := (.branch false t169569 [(2,t169570),(8,t169571)])
theorem t134262_ok : checkTreeNode 12 85 12 [1,3,0,7,11,5,9,10,0,6,2] [] [] t134262 = true := by
  dsimp only [t134262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169569_ok,t169570_ok,t169571_ok]
  decide +kernel
def t134261 : CertTree := (.conflictDup 1 3 5 7)
theorem t134261_ok : checkTreeNode 12 85 12 [1,3,11,7,0,5,9,10,0,6,2] [] [] t134261 = true := by
  decide +kernel
def t134260 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134260_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,9,10,0,6,2] [11] [] t134260 = true := by
  decide +kernel
def t134259 : CertTree := (.conflictDup 3 5 8 10)
theorem t134259_ok : checkTreeNode 12 85 12 [1,3,0,7,10,5,9,0,11,6,2] [] [] t134259 = true := by
  decide +kernel
def t134258 : CertTree := (.branch false t169566 [(2,t169567),(8,t169568)])
theorem t134258_ok : checkTreeNode 12 85 12 [1,3,0,7,10,5,9,11,0,6,2] [] [] t134258 = true := by
  dsimp only [t134258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169566_ok,t169567_ok,t169568_ok]
  decide +kernel
def t134257 : CertTree := (.conflictDup 1 3 5 7)
theorem t134257_ok : checkTreeNode 12 85 12 [1,3,11,7,10,5,9,0,0,6,2] [] [] t134257 = true := by
  decide +kernel
def t134256 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134256_ok : checkTreeNode 12 85 12 [1,3,0,7,10,5,9,0,0,6,2] [11] [] t134256 = true := by
  decide +kernel
def t134255 : CertTree := (.conflictDup 3 6 7 9)
theorem t134255_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,0,10,11,6,2] [] [] t134255 = true := by
  decide +kernel
def t134254 : CertTree := (.conflictDup 3 6 6 8)
theorem t134254_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,11,10,0,6,2] [] [] t134254 = true := by
  decide +kernel
def t134253 : CertTree := (.conflictDup 1 3 4 6)
theorem t134253_ok : checkTreeNode 12 85 12 [1,3,11,7,9,5,0,10,0,6,2] [] [] t134253 = true := by
  decide +kernel
def t134252 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134252_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,0,10,0,6,2] [11] [] t134252 = true := by
  decide +kernel
def t134251 : CertTree := (.branch false t169563 [(2,t169564),(7,t169565)])
theorem t134251_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,10,0,11,6,2] [] [] t134251 = true := by
  dsimp only [t134251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169563_ok,t169564_ok,t169565_ok]
  decide +kernel
def t134250 : CertTree := (.conflictDup 3 6 6 8)
theorem t134250_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,10,11,0,6,2] [] [] t134250 = true := by
  decide +kernel
def t134249 : CertTree := (.conflictDup 0 3 5 7)
theorem t134249_ok : checkTreeNode 12 85 12 [1,3,11,7,9,5,10,0,0,6,2] [] [] t134249 = true := by
  decide +kernel
def t134248 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134248_ok : checkTreeNode 12 85 12 [1,3,0,7,9,5,10,0,0,6,2] [11] [] t134248 = true := by
  decide +kernel
def t96111 : CertTree := (.conflictDup 6 8 8 11)
theorem t96111_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,7,10,9,6,2] [] [] t96111 = true := by
  decide +kernel
def t96110 : CertTree := (.conflictDup 4 6 8 10)
theorem t96110_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,7,0,9,6,2] [] [] t96110 = true := by
  decide +kernel
def t96109 : CertTree := (.branch false t134356 [(2,t134357),(4,t134358),(7,t134359)])
theorem t96109_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,7,0,9,6,2] [] [] t96109 = true := by
  dsimp only [t96109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134356_ok,t134357_ok,t134358_ok,t134359_ok]
  decide +kernel
def t96108 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t96108_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,7,0,9,6,2] [] [] t96108 = true := by
  decide +kernel
def t96107 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t96107_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,7,0,9,6,2] [10] [] t96107 = true := by
  decide +kernel
def t96106 : CertTree := (.conflictDup 6 8 8 10)
theorem t96106_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,7,9,10,6,2] [] [] t96106 = true := by
  decide +kernel
def t96105 : CertTree := (.branch false t134352 [(2,t134353),(3,t134354),(8,t134355)])
theorem t96105_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,7,9,0,6,2] [] [] t96105 = true := by
  dsimp only [t96105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134352_ok,t134353_ok,t134354_ok,t134355_ok]
  decide +kernel
def t96104 : CertTree := (.branch false t134348 [(2,t134349),(4,t134350),(8,t134351)])
theorem t96104_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,7,9,0,6,2] [] [] t96104 = true := by
  dsimp only [t96104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134348_ok,t134349_ok,t134350_ok,t134351_ok]
  decide +kernel
def t96103 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t96103_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,7,9,0,6,2] [] [] t96103 = true := by
  decide +kernel
def t96102 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t96102_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,7,9,0,6,2] [10] [] t96102 = true := by
  decide +kernel
def t96101 : CertTree := (.branch false t134344 [(2,t134345),(3,t134346),(7,t134347)])
theorem t96101_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,7,0,10,6,2] [] [] t96101 = true := by
  dsimp only [t96101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134344_ok,t134345_ok,t134346_ok,t134347_ok]
  decide +kernel
def t96100 : CertTree := (.branch false t134340 [(2,t134341),(3,t134342),(8,t134343)])
theorem t96100_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,7,10,0,6,2] [] [] t96100 = true := by
  dsimp only [t96100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134340_ok,t134341_ok,t134342_ok,t134343_ok]
  decide +kernel
def t96099 : CertTree := (.branch false t134336 [(2,t134337),(7,t134338),(8,t134339)])
theorem t96099_ok : checkTreeNode 12 85 11 [1,3,0,10,9,5,7,0,0,6,2] [] [] t96099 = true := by
  dsimp only [t96099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134336_ok,t134337_ok,t134338_ok,t134339_ok]
  decide +kernel
def t96098 : CertTree := (.conflictDup 0 3 4 6)
theorem t96098_ok : checkTreeNode 12 85 11 [1,3,10,0,9,5,7,0,0,6,2] [] [] t96098 = true := by
  decide +kernel
def t96097 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t96097_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,7,0,0,6,2] [10] [] t96097 = true := by
  decide +kernel
def t96096 : CertTree := (.branch false t134332 [(2,t134333),(4,t134334),(7,t134335)])
theorem t96096_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,7,0,10,6,2] [] [] t96096 = true := by
  dsimp only [t96096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134332_ok,t134333_ok,t134334_ok,t134335_ok]
  decide +kernel
def t96095 : CertTree := (.branch false t134328 [(2,t134329),(4,t134330),(8,t134331)])
theorem t96095_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,7,10,0,6,2] [] [] t96095 = true := by
  dsimp only [t96095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134328_ok,t134329_ok,t134330_ok,t134331_ok]
  decide +kernel
def t96094 : CertTree := (.branch false t134324 [(2,t134325),(7,t134326),(8,t134327)])
theorem t96094_ok : checkTreeNode 12 85 11 [1,3,0,9,10,5,7,0,0,6,2] [] [] t96094 = true := by
  dsimp only [t96094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134324_ok,t134325_ok,t134326_ok,t134327_ok]
  decide +kernel
def t96093 : CertTree := (.dual 1 [(1,p 0x4c8420294a)] [])
theorem t96093_ok : checkTreeNode 12 85 11 [1,3,10,9,0,5,7,0,0,6,2] [] [] t96093 = true := by
  decide +kernel
def t96092 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t96092_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,7,0,0,6,2] [10] [] t96092 = true := by
  decide +kernel
def t96091 : CertTree := (.branch false t134320 [(2,t134321),(3,t134322),(6,t134323)])
theorem t96091_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,0,10,9,6,2] [] [] t96091 = true := by
  dsimp only [t96091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134320_ok,t134321_ok,t134322_ok,t134323_ok]
  decide +kernel
def t96090 : CertTree := (.conflictDup 5 7 8 10)
theorem t96090_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,10,0,9,6,2] [] [] t96090 = true := by
  decide +kernel
def t96089 : CertTree := (.conflictDup 3 5 8 11)
theorem t96089_ok : checkTreeNode 12 85 11 [1,3,0,10,7,5,0,0,9,6,2] [] [] t96089 = true := by
  decide +kernel
def t96088 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t96088_ok : checkTreeNode 12 85 11 [1,3,10,0,7,5,0,0,9,6,2] [] [] t96088 = true := by
  decide +kernel
def t96087 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t96087_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,0,0,9,6,2] [10] [] t96087 = true := by
  decide +kernel
def t96086 : CertTree := (.branch false t134316 [(2,t134317),(3,t134318),(6,t134319)])
theorem t96086_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,0,9,10,6,2] [] [] t96086 = true := by
  dsimp only [t96086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134316_ok,t134317_ok,t134318_ok,t134319_ok]
  decide +kernel
def t96085 : CertTree := (.branch false t134312 [(2,t134313),(3,t134314),(8,t134315)])
theorem t96085_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,10,9,0,6,2] [] [] t96085 = true := by
  dsimp only [t96085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134312_ok,t134313_ok,t134314_ok,t134315_ok]
  decide +kernel
def t96084 : CertTree := (.branch false t134308 [(2,t134309),(6,t134310),(8,t134311)])
theorem t96084_ok : checkTreeNode 12 85 11 [1,3,0,10,7,5,0,9,0,6,2] [] [] t96084 = true := by
  dsimp only [t96084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134308_ok,t134309_ok,t134310_ok,t134311_ok]
  decide +kernel
def t96083 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t96083_ok : checkTreeNode 12 85 11 [1,3,10,0,7,5,0,9,0,6,2] [] [] t96083 = true := by
  decide +kernel
def t96082 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t96082_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,0,9,0,6,2] [10] [] t96082 = true := by
  decide +kernel
def t96081 : CertTree := (.branch false t134304 [(2,t134305),(3,t134306),(7,t134307)])
theorem t96081_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,9,0,10,6,2] [] [] t96081 = true := by
  dsimp only [t96081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134304_ok,t134305_ok,t134306_ok,t134307_ok]
  decide +kernel
def t96080 : CertTree := (.branch false t134300 [(2,t134301),(3,t134302),(8,t134303)])
theorem t96080_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,9,10,0,6,2] [] [] t96080 = true := by
  dsimp only [t96080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134300_ok,t134301_ok,t134302_ok,t134303_ok]
  decide +kernel
def t96079 : CertTree := (.branch false t134296 [(2,t134297),(7,t134298),(8,t134299)])
theorem t96079_ok : checkTreeNode 12 85 11 [1,3,0,10,7,5,9,0,0,6,2] [] [] t96079 = true := by
  dsimp only [t96079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134296_ok,t134297_ok,t134298_ok,t134299_ok]
  decide +kernel
def t96078 : CertTree := (.conflictDup 0 3 5 7)
theorem t96078_ok : checkTreeNode 12 85 11 [1,3,10,0,7,5,9,0,0,6,2] [] [] t96078 = true := by
  decide +kernel
def t96077 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t96077_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,9,0,0,6,2] [10] [] t96077 = true := by
  decide +kernel
def t96076 : CertTree := (.conflictDup 3 5 8 10)
theorem t96076_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,0,0,10,6,2] [] [] t96076 = true := by
  decide +kernel
def t96075 : CertTree := (.branch false t134292 [(2,t134293),(6,t134294),(8,t134295)])
theorem t96075_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,0,10,0,6,2] [] [] t96075 = true := by
  dsimp only [t96075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134292_ok,t134293_ok,t134294_ok,t134295_ok]
  decide +kernel
def t96074 : CertTree := (.branch false t134288 [(2,t134289),(7,t134290),(8,t134291)])
theorem t96074_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,10,0,0,6,2] [] [] t96074 = true := by
  dsimp only [t96074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134288_ok,t134289_ok,t134290_ok,t134291_ok]
  decide +kernel
def t96073 : CertTree := (.dual 5 [(1,p 0x5d544839839ca)] [])
theorem t96073_ok : checkTreeNode 12 85 11 [1,3,10,9,7,5,0,0,0,6,2] [] [] t96073 = true := by
  decide +kernel
def t96072 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t96072_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,0,0,0,6,2] [10] [] t96072 = true := by
  decide +kernel
def t96071 : CertTree := (.branch false t134284 [(2,t134285),(4,t134286),(6,t134287)])
theorem t96071_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,0,10,9,6,2] [] [] t96071 = true := by
  dsimp only [t96071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134284_ok,t134285_ok,t134286_ok,t134287_ok]
  decide +kernel
def t96070 : CertTree := (.conflictDup 5 7 8 10)
theorem t96070_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,10,0,9,6,2] [] [] t96070 = true := by
  decide +kernel
def t96069 : CertTree := (.conflictDup 3 5 8 11)
theorem t96069_ok : checkTreeNode 12 85 11 [1,3,0,7,10,5,0,0,9,6,2] [] [] t96069 = true := by
  decide +kernel
def t96068 : CertTree := (.conflictDup 2 4 8 11)
theorem t96068_ok : checkTreeNode 12 85 11 [1,3,10,7,0,5,0,0,9,6,2] [] [] t96068 = true := by
  decide +kernel
def t96067 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t96067_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,0,0,9,6,2] [10] [] t96067 = true := by
  decide +kernel
def t96066 : CertTree := (.branch false t134280 [(2,t134281),(4,t134282),(6,t134283)])
theorem t96066_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,0,9,10,6,2] [] [] t96066 = true := by
  dsimp only [t96066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134280_ok,t134281_ok,t134282_ok,t134283_ok]
  decide +kernel
def t96065 : CertTree := (.branch false t134276 [(2,t134277),(4,t134278),(8,t134279)])
theorem t96065_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,10,9,0,6,2] [] [] t96065 = true := by
  dsimp only [t96065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134276_ok,t134277_ok,t134278_ok,t134279_ok]
  decide +kernel
def t96064 : CertTree := (.branch false t134272 [(2,t134273),(6,t134274),(8,t134275)])
theorem t96064_ok : checkTreeNode 12 85 11 [1,3,0,7,10,5,0,9,0,6,2] [] [] t96064 = true := by
  dsimp only [t96064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134272_ok,t134273_ok,t134274_ok,t134275_ok]
  decide +kernel
def t96063 : CertTree := (.branch false t134268 [(4,t134269),(6,t134270),(8,t134271)])
theorem t96063_ok : checkTreeNode 12 85 11 [1,3,10,7,0,5,0,9,0,6,2] [] [] t96063 = true := by
  dsimp only [t96063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134268_ok,t134269_ok,t134270_ok,t134271_ok]
  decide +kernel
def t96062 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96062_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,0,9,0,6,2] [10] [] t96062 = true := by
  decide +kernel
def t96061 : CertTree := (.branch false t134264 [(2,t134265),(4,t134266),(7,t134267)])
theorem t96061_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,9,0,10,6,2] [] [] t96061 = true := by
  dsimp only [t96061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134264_ok,t134265_ok,t134266_ok,t134267_ok]
  decide +kernel
def t96060 : CertTree := (.branch false t134260 [(2,t134261),(4,t134262),(8,t134263)])
theorem t96060_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,9,10,0,6,2] [] [] t96060 = true := by
  dsimp only [t96060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134260_ok,t134261_ok,t134262_ok,t134263_ok]
  decide +kernel
def t96059 : CertTree := (.branch false t134256 [(2,t134257),(7,t134258),(8,t134259)])
theorem t96059_ok : checkTreeNode 12 85 11 [1,3,0,7,10,5,9,0,0,6,2] [] [] t96059 = true := by
  dsimp only [t96059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134256_ok,t134257_ok,t134258_ok,t134259_ok]
  decide +kernel
def t96058 : CertTree := (.conflictDup 0 3 5 7)
theorem t96058_ok : checkTreeNode 12 85 11 [1,3,10,7,0,5,9,0,0,6,2] [] [] t96058 = true := by
  decide +kernel
def t96057 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t96057_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,9,0,0,6,2] [10] [] t96057 = true := by
  decide +kernel
def t96056 : CertTree := (.conflictDup 3 5 8 10)
theorem t96056_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,0,0,10,6,2] [] [] t96056 = true := by
  decide +kernel
def t96055 : CertTree := (.branch false t134252 [(2,t134253),(6,t134254),(8,t134255)])
theorem t96055_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,0,10,0,6,2] [] [] t96055 = true := by
  dsimp only [t96055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134252_ok,t134253_ok,t134254_ok,t134255_ok]
  decide +kernel
def t96054 : CertTree := (.branch false t134248 [(2,t134249),(7,t134250),(8,t134251)])
theorem t96054_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,10,0,0,6,2] [] [] t96054 = true := by
  dsimp only [t96054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134248_ok,t134249_ok,t134250_ok,t134251_ok]
  decide +kernel
def t96053 : CertTree := (.conflictDup 0 3 4 6)
theorem t96053_ok : checkTreeNode 12 85 11 [1,3,10,7,9,5,0,0,0,6,2] [] [] t96053 = true := by
  decide +kernel
def t96052 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t96052_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,0,0,0,6,2] [10] [] t96052 = true := by
  decide +kernel
def t58755 : CertTree := (.branch false t96107 [(2,t96108),(3,t96109),(4,t96110),(7,t96111)])
theorem t58755_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,7,0,9,6,2] [] [] t58755 = true := by
  dsimp only [t58755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96107_ok,t96108_ok,t96109_ok,t96110_ok,t96111_ok]
  decide +kernel
def t58754 : CertTree := (.branch false t96102 [(2,t96103),(3,t96104),(4,t96105),(8,t96106)])
theorem t58754_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,7,9,0,6,2] [] [] t58754 = true := by
  dsimp only [t58754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96102_ok,t96103_ok,t96104_ok,t96105_ok,t96106_ok]
  decide +kernel
def t58753 : CertTree := (.branch false t96097 [(2,t96098),(3,t96099),(7,t96100),(8,t96101)])
theorem t58753_ok : checkTreeNode 12 85 10 [1,3,0,0,9,5,7,0,0,6,2] [] [] t58753 = true := by
  dsimp only [t58753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96097_ok,t96098_ok,t96099_ok,t96100_ok,t96101_ok]
  decide +kernel
def t58752 : CertTree := (.branch false t96092 [(2,t96093),(4,t96094),(7,t96095),(8,t96096)])
theorem t58752_ok : checkTreeNode 12 85 10 [1,3,0,9,0,5,7,0,0,6,2] [] [] t58752 = true := by
  dsimp only [t58752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96092_ok,t96093_ok,t96094_ok,t96095_ok,t96096_ok]
  decide +kernel
def t58751 : CertTree := (.conflictDup 1 3 5 7)
theorem t58751_ok : checkTreeNode 12 85 10 [1,3,9,0,0,5,7,0,0,6,2] [] [] t58751 = true := by
  decide +kernel
def t58750 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t58750_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,7,0,0,6,2] [9] [] t58750 = true := by
  decide +kernel
def t58749 : CertTree := (.branch false t96087 [(2,t96088),(3,t96089),(6,t96090),(7,t96091)])
theorem t58749_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,0,9,6,2] [] [] t58749 = true := by
  dsimp only [t58749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96087_ok,t96088_ok,t96089_ok,t96090_ok,t96091_ok]
  decide +kernel
def t58748 : CertTree := (.branch false t96082 [(2,t96083),(3,t96084),(6,t96085),(8,t96086)])
theorem t58748_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,9,0,6,2] [] [] t58748 = true := by
  dsimp only [t58748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96082_ok,t96083_ok,t96084_ok,t96085_ok,t96086_ok]
  decide +kernel
def t58747 : CertTree := (.branch false t96077 [(2,t96078),(3,t96079),(7,t96080),(8,t96081)])
theorem t58747_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,9,0,0,6,2] [] [] t58747 = true := by
  dsimp only [t58747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96077_ok,t96078_ok,t96079_ok,t96080_ok,t96081_ok]
  decide +kernel
def t58746 : CertTree := (.branch false t96072 [(2,t96073),(6,t96074),(7,t96075),(8,t96076)])
theorem t58746_ok : checkTreeNode 12 85 10 [1,3,0,9,7,5,0,0,0,6,2] [] [] t58746 = true := by
  dsimp only [t58746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96072_ok,t96073_ok,t96074_ok,t96075_ok,t96076_ok]
  decide +kernel
def t58745 : CertTree := (.conflictDup 1 3 4 6)
theorem t58745_ok : checkTreeNode 12 85 10 [1,3,9,0,7,5,0,0,0,6,2] [] [] t58745 = true := by
  decide +kernel
def t58744 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t58744_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,0,0,6,2] [9] [] t58744 = true := by
  decide +kernel
def t58743 : CertTree := (.branch false t96067 [(2,t96068),(4,t96069),(6,t96070),(7,t96071)])
theorem t58743_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,0,9,6,2] [] [] t58743 = true := by
  dsimp only [t58743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96067_ok,t96068_ok,t96069_ok,t96070_ok,t96071_ok]
  decide +kernel
def t58742 : CertTree := (.branch false t96062 [(2,t96063),(4,t96064),(6,t96065),(8,t96066)])
theorem t58742_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,9,0,6,2] [] [] t58742 = true := by
  dsimp only [t58742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96062_ok,t96063_ok,t96064_ok,t96065_ok,t96066_ok]
  decide +kernel
def t58741 : CertTree := (.branch false t96057 [(2,t96058),(4,t96059),(7,t96060),(8,t96061)])
theorem t58741_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,9,0,0,6,2] [] [] t58741 = true := by
  dsimp only [t58741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96057_ok,t96058_ok,t96059_ok,t96060_ok,t96061_ok]
  decide +kernel
def t58740 : CertTree := (.branch false t96052 [(2,t96053),(6,t96054),(7,t96055),(8,t96056)])
theorem t58740_ok : checkTreeNode 12 85 10 [1,3,0,7,9,5,0,0,0,6,2] [] [] t58740 = true := by
  dsimp only [t58740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96052_ok,t96053_ok,t96054_ok,t96055_ok,t96056_ok]
  decide +kernel
def t58739 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t58739_ok : checkTreeNode 12 85 10 [1,3,9,7,0,5,0,0,0,6,2] [] [] t58739 = true := by
  decide +kernel
def t58738 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t58738_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,0,0,6,2] [9] [] t58738 = true := by
  decide +kernel
def t31169 : CertTree := (.branch false t58750 [(2,t58751),(3,t58752),(4,t58753),(7,t58754),(8,t58755)])
theorem t31169_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,7,0,0,6,2] [] [] t31169 = true := by
  dsimp only [t31169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58750_ok,t58751_ok,t58752_ok,t58753_ok,t58754_ok,t58755_ok]
  decide +kernel
def t31168 : CertTree := (.branch false t58744 [(2,t58745),(3,t58746),(6,t58747),(7,t58748),(8,t58749)])
theorem t31168_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,0,0,0,6,2] [] [] t31168 = true := by
  dsimp only [t31168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58744_ok,t58745_ok,t58746_ok,t58747_ok,t58748_ok,t58749_ok]
  decide +kernel
def t31167 : CertTree := (.branch false t58738 [(2,t58739),(4,t58740),(6,t58741),(7,t58742),(8,t58743)])
theorem t31167_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,0,0,0,6,2] [] [] t31167 = true := by
  dsimp only [t31167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58738_ok,t58739_ok,t58740_ok,t58741_ok,t58742_ok,t58743_ok]
  decide +kernel
def t15572 : CertTree := (.advance 9 11 t31169)
theorem t15572_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,7,0,0,6,2] [] [] t15572 = true := by
  dsimp only [t15572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31169_ok]
  decide +kernel
def t15571 : CertTree := (.advance 9 11 t31168)
theorem t15571_ok : checkTreeNode 12 85 8 [1,3,0,0,7,5,0,0,0,6,2] [] [] t15571 = true := by
  dsimp only [t15571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31168_ok]
  decide +kernel
def t15570 : CertTree := (.advance 9 11 t31167)
theorem t15570_ok : checkTreeNode 12 85 8 [1,3,0,7,0,5,0,0,0,6,2] [] [] t15570 = true := by
  dsimp only [t15570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31167_ok]
  decide +kernel
end Pure12L85
