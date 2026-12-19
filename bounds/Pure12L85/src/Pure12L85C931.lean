import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210343 : CertTree := (.conflictDup 4 6 8 11)
theorem t210343_ok : checkTreeNode 12 85 17 [1,3,10,8,12,11,6,9,16,2,5] [] [] t210343 = true := by
  decide +kernel
def t210342 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210342_ok : checkTreeNode 12 85 17 [1,3,10,8,12,11,6,9,0,2,5] [16] [] t210342 = true := by
  decide +kernel
def t208727 : CertTree := (.branch false t210342 [(8,t210343)])
theorem t208727_ok : checkTreeNode 12 85 16 [1,3,10,8,12,11,6,9,0,2,5] [] [] t208727 = true := by
  dsimp only [t208727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210342_ok,t210343_ok]
  decide +kernel
def t203193 : CertTree := (.advance 6 8 t208727)
theorem t203193_ok : checkTreeNode 12 85 15 [1,3,10,8,12,11,6,9,0,2,5] [] [] t203193 = true := by
  dsimp only [t203193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208727_ok]
  decide +kernel
def t203192 : CertTree := (.conflictDup 2 4 7 10)
theorem t203192_ok : checkTreeNode 12 85 15 [1,3,14,9,11,6,12,13,8,2,5] [] [] t203192 = true := by
  decide +kernel
def t203191 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t203191_ok : checkTreeNode 12 85 15 [1,3,0,9,11,6,12,13,8,2,5] [14] [] t203191 = true := by
  decide +kernel
def t203190 : CertTree := (.conflictDup 3 5 8 11)
theorem t203190_ok : checkTreeNode 12 85 15 [1,3,9,11,10,6,0,8,14,2,5] [] [] t203190 = true := by
  decide +kernel
def t203189 : CertTree := (.conflictDup 2 4 5 7)
theorem t203189_ok : checkTreeNode 12 85 15 [1,3,9,11,10,6,14,8,0,2,5] [] [] t203189 = true := by
  decide +kernel
def t203188 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t203188_ok : checkTreeNode 12 85 15 [1,3,9,11,10,6,0,8,0,2,5] [14] [] t203188 = true := by
  decide +kernel
def t203187 : CertTree := (.conflictDup 3 5 8 11)
theorem t203187_ok : checkTreeNode 12 85 15 [1,3,9,10,11,6,0,8,14,2,5] [] [] t203187 = true := by
  decide +kernel
def t203186 : CertTree := (.conflictDup 1 4 6 8)
theorem t203186_ok : checkTreeNode 12 85 15 [1,3,9,10,11,6,14,8,0,2,5] [] [] t203186 = true := by
  decide +kernel
def t203185 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t203185_ok : checkTreeNode 12 85 15 [1,3,9,10,11,6,0,8,0,2,5] [14] [] t203185 = true := by
  decide +kernel
def t190411 : CertTree := (.advance 0 3 t203193)
theorem t190411_ok : checkTreeNode 12 85 14 [1,3,10,8,12,11,6,9,0,2,5] [] [] t190411 = true := by
  dsimp only [t190411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203193_ok]
  decide +kernel
def t190410 : CertTree := (.conflictDup 3 5 6 8)
theorem t190410_ok : checkTreeNode 12 85 14 [1,3,0,8,11,9,6,13,10,2,5] [] [] t190410 = true := by
  decide +kernel
def t190409 : CertTree := (.conflictDup 0 3 8 11)
theorem t190409_ok : checkTreeNode 12 85 14 [1,3,13,8,11,9,6,0,10,2,5] [] [] t190409 = true := by
  decide +kernel
def t190408 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190408_ok : checkTreeNode 12 85 14 [1,3,0,8,11,9,6,0,10,2,5] [13] [] t190408 = true := by
  decide +kernel
def t190407 : CertTree := (.conflictDup 4 6 7 9)
theorem t190407_ok : checkTreeNode 12 85 14 [1,3,0,9,13,6,12,11,8,2,5] [] [] t190407 = true := by
  decide +kernel
def t190406 : CertTree := (.conflictDup 0 4 7 11)
theorem t190406_ok : checkTreeNode 12 85 14 [1,3,13,9,0,6,12,11,8,2,5] [] [] t190406 = true := by
  decide +kernel
def t190405 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190405_ok : checkTreeNode 12 85 14 [1,3,0,9,0,6,12,11,8,2,5] [13] [] t190405 = true := by
  decide +kernel
def t190404 : CertTree := (.conflictDup 3 5 7 10)
theorem t190404_ok : checkTreeNode 12 85 14 [1,3,0,9,13,6,11,12,8,2,5] [] [] t190404 = true := by
  decide +kernel
def t190403 : CertTree := (.conflictDup 2 4 7 10)
theorem t190403_ok : checkTreeNode 12 85 14 [1,3,13,9,0,6,11,12,8,2,5] [] [] t190403 = true := by
  decide +kernel
def t190402 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190402_ok : checkTreeNode 12 85 14 [1,3,0,9,0,6,11,12,8,2,5] [13] [] t190402 = true := by
  decide +kernel
def t190401 : CertTree := (.conflictDup 3 5 7 9)
theorem t190401_ok : checkTreeNode 12 85 14 [1,3,0,9,12,6,11,13,8,2,5] [] [] t190401 = true := by
  decide +kernel
def t190400 : CertTree := (.conflictDup 0 3 5 7)
theorem t190400_ok : checkTreeNode 12 85 14 [1,3,13,9,12,6,11,0,8,2,5] [] [] t190400 = true := by
  decide +kernel
def t190399 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190399_ok : checkTreeNode 12 85 14 [1,3,0,9,12,6,11,0,8,2,5] [13] [] t190399 = true := by
  decide +kernel
def t190398 : CertTree := (.branch false t203191 [(2,t203192)])
theorem t190398_ok : checkTreeNode 12 85 14 [1,3,0,9,11,6,12,13,8,2,5] [] [] t190398 = true := by
  dsimp only [t190398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203191_ok,t203192_ok]
  decide +kernel
def t190397 : CertTree := (.conflictDup 0 3 4 6)
theorem t190397_ok : checkTreeNode 12 85 14 [1,3,13,9,11,6,12,0,8,2,5] [] [] t190397 = true := by
  decide +kernel
def t190396 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190396_ok : checkTreeNode 12 85 14 [1,3,0,9,11,6,12,0,8,2,5] [13] [] t190396 = true := by
  decide +kernel
def t190395 : CertTree := (.branch false t203188 [(6,t203189),(8,t203190)])
theorem t190395_ok : checkTreeNode 12 85 14 [1,3,9,11,10,6,0,8,0,2,5] [] [] t190395 = true := by
  dsimp only [t190395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203188_ok,t203189_ok,t203190_ok]
  decide +kernel
def t190394 : CertTree := (.branch false t203185 [(6,t203186),(8,t203187)])
theorem t190394_ok : checkTreeNode 12 85 14 [1,3,9,10,11,6,0,8,0,2,5] [] [] t190394 = true := by
  dsimp only [t190394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203185_ok,t203186_ok,t203187_ok]
  decide +kernel
def t164956 : CertTree := (.conflictDup 3 5 6 8)
theorem t164956_ok : checkTreeNode 12 85 13 [1,3,0,8,10,0,6,12,9,2,5] [] [] t164956 = true := by
  decide +kernel
def t164955 : CertTree := (.conflictDup 3 5 5 7)
theorem t164955_ok : checkTreeNode 12 85 13 [1,3,0,8,10,12,6,0,9,2,5] [] [] t164955 = true := by
  decide +kernel
def t164954 : CertTree := (.conflictDup 0 3 8 11)
theorem t164954_ok : checkTreeNode 12 85 13 [1,3,12,8,10,0,6,0,9,2,5] [] [] t164954 = true := by
  decide +kernel
def t164953 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164953_ok : checkTreeNode 12 85 13 [1,3,0,8,10,0,6,0,9,2,5] [12] [] t164953 = true := by
  decide +kernel
def t164952 : CertTree := (.conflictDup 4 6 7 10)
theorem t164952_ok : checkTreeNode 12 85 13 [1,3,0,8,12,10,6,9,11,2,5] [] [] t164952 = true := by
  decide +kernel
def t164951 : CertTree := (.conflictDup 2 4 7 9)
theorem t164951_ok : checkTreeNode 12 85 13 [1,3,12,8,0,10,6,9,11,2,5] [] [] t164951 = true := by
  decide +kernel
def t164950 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t164950_ok : checkTreeNode 12 85 13 [1,3,0,8,0,10,6,9,11,2,5] [12] [] t164950 = true := by
  decide +kernel
def t164949 : CertTree := (.conflictDup 3 5 8 11)
theorem t164949_ok : checkTreeNode 12 85 13 [1,3,0,8,11,10,6,9,12,2,5] [] [] t164949 = true := by
  decide +kernel
def t164948 : CertTree := (.conflictDup 1 3 6 8)
theorem t164948_ok : checkTreeNode 12 85 13 [1,3,12,8,11,10,6,9,0,2,5] [] [] t164948 = true := by
  decide +kernel
def t164947 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164947_ok : checkTreeNode 12 85 13 [1,3,0,8,11,10,6,9,0,2,5] [12] [] t164947 = true := by
  decide +kernel
def t164946 : CertTree := (.conflictDup 4 6 7 9)
theorem t164946_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,6,9,12,2,5] [] [] t164946 = true := by
  decide +kernel
def t164945 : CertTree := (.conflictDup 1 3 6 8)
theorem t164945_ok : checkTreeNode 12 85 13 [1,3,12,8,10,11,6,9,0,2,5] [] [] t164945 = true := by
  decide +kernel
def t164944 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164944_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,6,9,0,2,5] [12] [] t164944 = true := by
  decide +kernel
def t164943 : CertTree := (.conflictDup 0 3 8 10)
theorem t164943_ok : checkTreeNode 12 85 13 [1,3,10,8,0,11,6,9,12,2,5] [] [] t164943 = true := by
  decide +kernel
def t164942 : CertTree := (.advance 1 3 t190411)
theorem t164942_ok : checkTreeNode 12 85 13 [1,3,10,8,12,11,6,9,0,2,5] [] [] t164942 = true := by
  dsimp only [t164942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190411_ok]
  decide +kernel
def t164941 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t164941_ok : checkTreeNode 12 85 13 [1,3,10,8,0,11,6,9,0,2,5] [12] [] t164941 = true := by
  decide +kernel
def t164940 : CertTree := (.conflictDup 3 5 8 11)
theorem t164940_ok : checkTreeNode 12 85 13 [1,3,10,8,11,0,6,9,12,2,5] [] [] t164940 = true := by
  decide +kernel
def t164939 : CertTree := (.conflictDup 2 4 5 7)
theorem t164939_ok : checkTreeNode 12 85 13 [1,3,10,8,11,12,6,9,0,2,5] [] [] t164939 = true := by
  decide +kernel
def t164938 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t164938_ok : checkTreeNode 12 85 13 [1,3,10,8,11,0,6,9,0,2,5] [12] [] t164938 = true := by
  decide +kernel
def t164937 : CertTree := (.branch false t190408 [(2,t190409),(7,t190410)])
theorem t164937_ok : checkTreeNode 12 85 13 [1,3,0,8,11,9,6,0,10,2,5] [] [] t164937 = true := by
  dsimp only [t164937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190408_ok,t190409_ok,t190410_ok]
  decide +kernel
def t164936 : CertTree := (.conflictDup 4 6 7 9)
theorem t164936_ok : checkTreeNode 12 85 13 [1,3,0,8,12,9,6,10,11,2,5] [] [] t164936 = true := by
  decide +kernel
def t164935 : CertTree := (.conflictDup 1 4 7 10)
theorem t164935_ok : checkTreeNode 12 85 13 [1,3,12,8,0,9,6,10,11,2,5] [] [] t164935 = true := by
  decide +kernel
def t164934 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t164934_ok : checkTreeNode 12 85 13 [1,3,0,8,0,9,6,10,11,2,5] [12] [] t164934 = true := by
  decide +kernel
def t164933 : CertTree := (.conflictDup 3 5 8 11)
theorem t164933_ok : checkTreeNode 12 85 13 [1,3,0,8,11,9,6,10,12,2,5] [] [] t164933 = true := by
  decide +kernel
def t164932 : CertTree := (.conflictDup 0 3 6 8)
theorem t164932_ok : checkTreeNode 12 85 13 [1,3,12,8,11,9,6,10,0,2,5] [] [] t164932 = true := by
  decide +kernel
def t164931 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164931_ok : checkTreeNode 12 85 13 [1,3,0,8,11,9,6,10,0,2,5] [12] [] t164931 = true := by
  decide +kernel
def t164930 : CertTree := (.conflictDup 4 6 8 11)
theorem t164930_ok : checkTreeNode 12 85 13 [1,3,0,8,10,9,6,11,12,2,5] [] [] t164930 = true := by
  decide +kernel
def t164929 : CertTree := (.conflictDup 1 3 5 7)
theorem t164929_ok : checkTreeNode 12 85 13 [1,3,12,8,10,9,6,11,0,2,5] [] [] t164929 = true := by
  decide +kernel
def t164928 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164928_ok : checkTreeNode 12 85 13 [1,3,0,8,10,9,6,11,0,2,5] [12] [] t164928 = true := by
  decide +kernel
def t164927 : CertTree := (.conflictDup 5 7 8 11)
theorem t164927_ok : checkTreeNode 12 85 13 [1,3,0,8,9,12,6,10,11,2,5] [] [] t164927 = true := by
  decide +kernel
def t164926 : CertTree := (.conflictDup 1 4 7 10)
theorem t164926_ok : checkTreeNode 12 85 13 [1,3,12,8,9,0,6,10,11,2,5] [] [] t164926 = true := by
  decide +kernel
def t164925 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164925_ok : checkTreeNode 12 85 13 [1,3,0,8,9,0,6,10,11,2,5] [12] [] t164925 = true := by
  decide +kernel
def t164924 : CertTree := (.conflictDup 2 4 8 11)
theorem t164924_ok : checkTreeNode 12 85 13 [1,3,11,8,9,0,6,10,12,2,5] [] [] t164924 = true := by
  decide +kernel
def t164923 : CertTree := (.conflictDup 2 5 5 8)
theorem t164923_ok : checkTreeNode 12 85 13 [1,3,11,8,9,12,6,10,0,2,5] [] [] t164923 = true := by
  decide +kernel
def t164922 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t164922_ok : checkTreeNode 12 85 13 [1,3,11,8,9,0,6,10,0,2,5] [12] [] t164922 = true := by
  decide +kernel
def t164921 : CertTree := (.conflictDup 6 8 8 11)
theorem t164921_ok : checkTreeNode 12 85 13 [1,3,0,8,9,10,6,12,11,2,5] [] [] t164921 = true := by
  decide +kernel
def t164920 : CertTree := (.conflictDup 0 3 5 7)
theorem t164920_ok : checkTreeNode 12 85 13 [1,3,12,8,9,10,6,0,11,2,5] [] [] t164920 = true := by
  decide +kernel
def t164919 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164919_ok : checkTreeNode 12 85 13 [1,3,0,8,9,10,6,0,11,2,5] [12] [] t164919 = true := by
  decide +kernel
def t164918 : CertTree := (.branch false t190405 [(2,t190406),(4,t190407)])
theorem t164918_ok : checkTreeNode 12 85 13 [1,3,0,9,0,6,12,11,8,2,5] [] [] t164918 = true := by
  dsimp only [t164918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190405_ok,t190406_ok,t190407_ok]
  decide +kernel
def t164917 : CertTree := (.conflictDup 3 5 7 10)
theorem t164917_ok : checkTreeNode 12 85 13 [1,3,0,9,12,6,0,11,8,2,5] [] [] t164917 = true := by
  decide +kernel
def t164916 : CertTree := (.conflictDup 1 3 8 11)
theorem t164916_ok : checkTreeNode 12 85 13 [1,3,12,9,0,6,0,11,8,2,5] [] [] t164916 = true := by
  decide +kernel
def t164915 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t164915_ok : checkTreeNode 12 85 13 [1,3,0,9,0,6,0,11,8,2,5] [12] [] t164915 = true := by
  decide +kernel
def t164914 : CertTree := (.branch false t190402 [(2,t190403),(4,t190404)])
theorem t164914_ok : checkTreeNode 12 85 13 [1,3,0,9,0,6,11,12,8,2,5] [] [] t164914 = true := by
  dsimp only [t164914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190402_ok,t190403_ok,t190404_ok]
  decide +kernel
def t164913 : CertTree := (.branch false t190399 [(2,t190400),(7,t190401)])
theorem t164913_ok : checkTreeNode 12 85 13 [1,3,0,9,12,6,11,0,8,2,5] [] [] t164913 = true := by
  dsimp only [t164913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190399_ok,t190400_ok,t190401_ok]
  decide +kernel
def t164912 : CertTree := (.conflictDup 1 3 8 11)
theorem t164912_ok : checkTreeNode 12 85 13 [1,3,12,9,0,6,11,0,8,2,5] [] [] t164912 = true := by
  decide +kernel
def t164911 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t164911_ok : checkTreeNode 12 85 13 [1,3,0,9,0,6,11,0,8,2,5] [12] [] t164911 = true := by
  decide +kernel
def t164910 : CertTree := (.conflictDup 3 5 7 9)
theorem t164910_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,0,12,8,2,5] [] [] t164910 = true := by
  decide +kernel
def t164909 : CertTree := (.branch false t190396 [(2,t190397),(7,t190398)])
theorem t164909_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,12,0,8,2,5] [] [] t164909 = true := by
  dsimp only [t164909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190396_ok,t190397_ok,t190398_ok]
  decide +kernel
def t164908 : CertTree := (.conflictDup 1 3 8 11)
theorem t164908_ok : checkTreeNode 12 85 13 [1,3,12,9,11,6,0,0,8,2,5] [] [] t164908 = true := by
  decide +kernel
def t164907 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t164907_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,0,0,8,2,5] [12] [] t164907 = true := by
  decide +kernel
def t164906 : CertTree := (.conflictDup 3 6 6 9)
theorem t164906_ok : checkTreeNode 12 85 13 [1,3,0,12,10,6,9,8,11,2,5] [] [] t164906 = true := by
  decide +kernel
def t164905 : CertTree := (.conflictDup 1 3 5 7)
theorem t164905_ok : checkTreeNode 12 85 13 [1,3,12,0,10,6,9,8,11,2,5] [] [] t164905 = true := by
  decide +kernel
def t164904 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t164904_ok : checkTreeNode 12 85 13 [1,3,0,0,10,6,9,8,11,2,5] [12] [] t164904 = true := by
  decide +kernel
def t164903 : CertTree := (.conflictDup 3 6 7 11)
theorem t164903_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,9,8,12,2,5] [] [] t164903 = true := by
  decide +kernel
def t164902 : CertTree := (.conflictDup 2 4 5 8)
theorem t164902_ok : checkTreeNode 12 85 13 [1,3,12,11,10,6,9,8,0,2,5] [] [] t164902 = true := by
  decide +kernel
def t164901 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164901_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,9,8,0,2,5] [12] [] t164901 = true := by
  decide +kernel
def t164900 : CertTree := (.conflictDup 4 6 8 11)
theorem t164900_ok : checkTreeNode 12 85 13 [1,3,0,10,12,6,9,8,11,2,5] [] [] t164900 = true := by
  decide +kernel
def t164899 : CertTree := (.conflictDup 0 4 7 11)
theorem t164899_ok : checkTreeNode 12 85 13 [1,3,12,10,0,6,9,8,11,2,5] [] [] t164899 = true := by
  decide +kernel
def t164898 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t164898_ok : checkTreeNode 12 85 13 [1,3,0,10,0,6,9,8,11,2,5] [12] [] t164898 = true := by
  decide +kernel
def t164897 : CertTree := (.conflictDup 0 3 8 10)
theorem t164897_ok : checkTreeNode 12 85 13 [1,3,10,11,0,6,9,8,12,2,5] [] [] t164897 = true := by
  decide +kernel
def t164896 : CertTree := (.conflictDup 3 5 5 8)
theorem t164896_ok : checkTreeNode 12 85 13 [1,3,10,11,12,6,9,8,0,2,5] [] [] t164896 = true := by
  decide +kernel
def t164895 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t164895_ok : checkTreeNode 12 85 13 [1,3,10,11,0,6,9,8,0,2,5] [12] [] t164895 = true := by
  decide +kernel
def t164894 : CertTree := (.conflictDup 3 5 7 9)
theorem t164894_ok : checkTreeNode 12 85 13 [1,3,0,11,9,6,10,8,12,2,5] [] [] t164894 = true := by
  decide +kernel
def t164893 : CertTree := (.conflictDup 0 3 5 7)
theorem t164893_ok : checkTreeNode 12 85 13 [1,3,12,11,9,6,10,8,0,2,5] [] [] t164893 = true := by
  decide +kernel
def t164892 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164892_ok : checkTreeNode 12 85 13 [1,3,0,11,9,6,10,8,0,2,5] [12] [] t164892 = true := by
  decide +kernel
def t164891 : CertTree := (.conflictDup 6 8 8 11)
theorem t164891_ok : checkTreeNode 12 85 13 [1,3,10,0,9,6,11,8,12,2,5] [] [] t164891 = true := by
  decide +kernel
def t164890 : CertTree := (.conflictDup 1 4 5 8)
theorem t164890_ok : checkTreeNode 12 85 13 [1,3,10,12,9,6,11,8,0,2,5] [] [] t164890 = true := by
  decide +kernel
def t164889 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t164889_ok : checkTreeNode 12 85 13 [1,3,10,0,9,6,11,8,0,2,5] [12] [] t164889 = true := by
  decide +kernel
def t164888 : CertTree := (.conflictDup 0 3 8 10)
theorem t164888_ok : checkTreeNode 12 85 13 [1,3,10,11,9,6,0,8,12,2,5] [] [] t164888 = true := by
  decide +kernel
def t164887 : CertTree := (.conflictDup 3 5 6 8)
theorem t164887_ok : checkTreeNode 12 85 13 [1,3,10,11,9,6,12,8,0,2,5] [] [] t164887 = true := by
  decide +kernel
def t164886 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t164886_ok : checkTreeNode 12 85 13 [1,3,10,11,9,6,0,8,0,2,5] [12] [] t164886 = true := by
  decide +kernel
def t164885 : CertTree := (.conflictDup 4 7 7 11)
theorem t164885_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,10,8,12,2,5] [] [] t164885 = true := by
  decide +kernel
def t164884 : CertTree := (.conflictDup 1 4 5 8)
theorem t164884_ok : checkTreeNode 12 85 13 [1,3,12,9,11,6,10,8,0,2,5] [] [] t164884 = true := by
  decide +kernel
def t164883 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164883_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,10,8,0,2,5] [12] [] t164883 = true := by
  decide +kernel
def t164882 : CertTree := (.conflictDup 3 5 8 11)
theorem t164882_ok : checkTreeNode 12 85 13 [1,3,11,9,10,6,0,8,12,2,5] [] [] t164882 = true := by
  decide +kernel
def t164881 : CertTree := (.conflictDup 2 4 6 8)
theorem t164881_ok : checkTreeNode 12 85 13 [1,3,11,9,10,6,12,8,0,2,5] [] [] t164881 = true := by
  decide +kernel
def t164880 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t164880_ok : checkTreeNode 12 85 13 [1,3,11,9,10,6,0,8,0,2,5] [12] [] t164880 = true := by
  decide +kernel
def t164879 : CertTree := (.conflictDup 2 4 8 11)
theorem t164879_ok : checkTreeNode 12 85 13 [1,3,10,9,11,6,0,8,12,2,5] [] [] t164879 = true := by
  decide +kernel
def t164878 : CertTree := (.conflictDup 3 5 6 8)
theorem t164878_ok : checkTreeNode 12 85 13 [1,3,10,9,11,6,12,8,0,2,5] [] [] t164878 = true := by
  decide +kernel
def t164877 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t164877_ok : checkTreeNode 12 85 13 [1,3,10,9,11,6,0,8,0,2,5] [12] [] t164877 = true := by
  decide +kernel
def t164876 : CertTree := (.advance 0 3 t190395)
theorem t164876_ok : checkTreeNode 12 85 13 [1,3,9,11,10,6,0,8,0,2,5] [] [] t164876 = true := by
  dsimp only [t164876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190395_ok]
  decide +kernel
def t164875 : CertTree := (.advance 0 3 t190394)
theorem t164875_ok : checkTreeNode 12 85 13 [1,3,9,10,11,6,0,8,0,2,5] [] [] t164875 = true := by
  dsimp only [t164875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190394_ok]
  decide +kernel
def t128067 : CertTree := (.branch false t164953 [(2,t164954),(5,t164955),(7,t164956)])
theorem t128067_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,6,0,9,2,5] [] [] t128067 = true := by
  dsimp only [t128067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164953_ok,t164954_ok,t164955_ok,t164956_ok]
  decide +kernel
def t128066 : CertTree := (.branch false t164950 [(2,t164951),(4,t164952)])
theorem t128066_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,6,9,11,2,5] [] [] t128066 = true := by
  dsimp only [t128066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164950_ok,t164951_ok,t164952_ok]
  decide +kernel
def t128065 : CertTree := (.branch false t164947 [(2,t164948),(8,t164949)])
theorem t128065_ok : checkTreeNode 12 85 12 [1,3,0,8,11,10,6,9,0,2,5] [] [] t128065 = true := by
  dsimp only [t128065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164947_ok,t164948_ok,t164949_ok]
  decide +kernel
def t128064 : CertTree := (.conflictDup 0 3 6 8)
theorem t128064_ok : checkTreeNode 12 85 12 [1,3,11,8,0,10,6,9,0,2,5] [] [] t128064 = true := by
  decide +kernel
def t128063 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128063_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,6,9,0,2,5] [11] [] t128063 = true := by
  decide +kernel
def t128062 : CertTree := (.conflictDup 3 5 8 11)
theorem t128062_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,6,9,11,2,5] [] [] t128062 = true := by
  decide +kernel
def t128061 : CertTree := (.branch false t164944 [(2,t164945),(8,t164946)])
theorem t128061_ok : checkTreeNode 12 85 12 [1,3,0,8,10,11,6,9,0,2,5] [] [] t128061 = true := by
  dsimp only [t128061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164944_ok,t164945_ok,t164946_ok]
  decide +kernel
def t128060 : CertTree := (.conflictDup 0 3 6 8)
theorem t128060_ok : checkTreeNode 12 85 12 [1,3,11,8,10,0,6,9,0,2,5] [] [] t128060 = true := by
  decide +kernel
def t128059 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128059_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,6,9,0,2,5] [11] [] t128059 = true := by
  decide +kernel
def t128058 : CertTree := (.conflictDup 2 4 8 11)
theorem t128058_ok : checkTreeNode 12 85 12 [1,3,10,8,0,0,6,9,11,2,5] [] [] t128058 = true := by
  decide +kernel
def t128057 : CertTree := (.branch false t164941 [(4,t164942),(8,t164943)])
theorem t128057_ok : checkTreeNode 12 85 12 [1,3,10,8,0,11,6,9,0,2,5] [] [] t128057 = true := by
  dsimp only [t128057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164941_ok,t164942_ok,t164943_ok]
  decide +kernel
def t128056 : CertTree := (.branch false t164938 [(5,t164939),(8,t164940)])
theorem t128056_ok : checkTreeNode 12 85 12 [1,3,10,8,11,0,6,9,0,2,5] [] [] t128056 = true := by
  dsimp only [t128056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164938_ok,t164939_ok,t164940_ok]
  decide +kernel
def t128055 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t128055_ok : checkTreeNode 12 85 12 [1,3,10,8,0,0,6,9,0,2,5] [11] [] t128055 = true := by
  decide +kernel
def t128054 : CertTree := (.conflictDup 6 8 8 11)
theorem t128054_ok : checkTreeNode 12 85 12 [1,3,0,8,0,9,6,11,10,2,5] [] [] t128054 = true := by
  decide +kernel
def t128053 : CertTree := (.advance 8 10 t164937)
theorem t128053_ok : checkTreeNode 12 85 12 [1,3,0,8,11,9,6,0,10,2,5] [] [] t128053 = true := by
  dsimp only [t128053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164937_ok]
  decide +kernel
def t128052 : CertTree := (.conflictDup 0 3 5 7)
theorem t128052_ok : checkTreeNode 12 85 12 [1,3,11,8,0,9,6,0,10,2,5] [] [] t128052 = true := by
  decide +kernel
def t128051 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t128051_ok : checkTreeNode 12 85 12 [1,3,0,8,0,9,6,0,10,2,5] [11] [] t128051 = true := by
  decide +kernel
def t128050 : CertTree := (.branch false t164934 [(2,t164935),(4,t164936)])
theorem t128050_ok : checkTreeNode 12 85 12 [1,3,0,8,0,9,6,10,11,2,5] [] [] t128050 = true := by
  dsimp only [t128050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164934_ok,t164935_ok,t164936_ok]
  decide +kernel
def t128049 : CertTree := (.branch false t164931 [(2,t164932),(8,t164933)])
theorem t128049_ok : checkTreeNode 12 85 12 [1,3,0,8,11,9,6,10,0,2,5] [] [] t128049 = true := by
  dsimp only [t128049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164931_ok,t164932_ok,t164933_ok]
  decide +kernel
def t128048 : CertTree := (.conflictDup 0 3 5 7)
theorem t128048_ok : checkTreeNode 12 85 12 [1,3,11,8,0,9,6,10,0,2,5] [] [] t128048 = true := by
  decide +kernel
def t128047 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128047_ok : checkTreeNode 12 85 12 [1,3,0,8,0,9,6,10,0,2,5] [11] [] t128047 = true := by
  decide +kernel
def t128046 : CertTree := (.conflictDup 3 5 8 11)
theorem t128046_ok : checkTreeNode 12 85 12 [1,3,0,8,10,9,6,0,11,2,5] [] [] t128046 = true := by
  decide +kernel
def t128045 : CertTree := (.branch false t164928 [(2,t164929),(8,t164930)])
theorem t128045_ok : checkTreeNode 12 85 12 [1,3,0,8,10,9,6,11,0,2,5] [] [] t128045 = true := by
  dsimp only [t128045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164928_ok,t164929_ok,t164930_ok]
  decide +kernel
def t128044 : CertTree := (.conflictDup 0 3 5 7)
theorem t128044_ok : checkTreeNode 12 85 12 [1,3,11,8,10,9,6,0,0,2,5] [] [] t128044 = true := by
  decide +kernel
def t128043 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128043_ok : checkTreeNode 12 85 12 [1,3,0,8,10,9,6,0,0,2,5] [11] [] t128043 = true := by
  decide +kernel
def t128042 : CertTree := (.branch false t164925 [(2,t164926),(5,t164927)])
theorem t128042_ok : checkTreeNode 12 85 12 [1,3,0,8,9,0,6,10,11,2,5] [] [] t128042 = true := by
  dsimp only [t128042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164925_ok,t164926_ok,t164927_ok]
  decide +kernel
def t128041 : CertTree := (.conflictDup 3 5 5 7)
theorem t128041_ok : checkTreeNode 12 85 12 [1,3,0,8,9,11,6,10,0,2,5] [] [] t128041 = true := by
  decide +kernel
def t128040 : CertTree := (.branch false t164922 [(5,t164923),(8,t164924)])
theorem t128040_ok : checkTreeNode 12 85 12 [1,3,11,8,9,0,6,10,0,2,5] [] [] t128040 = true := by
  dsimp only [t128040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164922_ok,t164923_ok,t164924_ok]
  decide +kernel
def t128039 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128039_ok : checkTreeNode 12 85 12 [1,3,0,8,9,0,6,10,0,2,5] [11] [] t128039 = true := by
  decide +kernel
def t128038 : CertTree := (.branch false t164919 [(2,t164920),(7,t164921)])
theorem t128038_ok : checkTreeNode 12 85 12 [1,3,0,8,9,10,6,0,11,2,5] [] [] t128038 = true := by
  dsimp only [t128038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164919_ok,t164920_ok,t164921_ok]
  decide +kernel
def t128037 : CertTree := (.conflictDup 3 5 6 8)
theorem t128037_ok : checkTreeNode 12 85 12 [1,3,0,8,9,10,6,11,0,2,5] [] [] t128037 = true := by
  decide +kernel
def t128036 : CertTree := (.conflictDup 2 4 4 6)
theorem t128036_ok : checkTreeNode 12 85 12 [1,3,11,8,9,10,6,0,0,2,5] [] [] t128036 = true := by
  decide +kernel
def t128035 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128035_ok : checkTreeNode 12 85 12 [1,3,0,8,9,10,6,0,0,2,5] [11] [] t128035 = true := by
  decide +kernel
def t128034 : CertTree := (.branch false t164915 [(2,t164916),(4,t164917),(6,t164918)])
theorem t128034_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,0,11,8,2,5] [] [] t128034 = true := by
  dsimp only [t128034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164915_ok,t164916_ok,t164917_ok,t164918_ok]
  decide +kernel
def t128033 : CertTree := (.branch false t164911 [(2,t164912),(4,t164913),(7,t164914)])
theorem t128033_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,11,0,8,2,5] [] [] t128033 = true := by
  dsimp only [t128033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164911_ok,t164912_ok,t164913_ok,t164914_ok]
  decide +kernel
def t128032 : CertTree := (.branch false t164907 [(2,t164908),(6,t164909),(7,t164910)])
theorem t128032_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,0,0,8,2,5] [] [] t128032 = true := by
  dsimp only [t128032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164907_ok,t164908_ok,t164909_ok,t164910_ok]
  decide +kernel
def t128031 : CertTree := (.conflictDup 0 3 8 11)
theorem t128031_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,0,0,8,2,5] [] [] t128031 = true := by
  decide +kernel
def t128030 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t128030_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,0,0,8,2,5] [11] [] t128030 = true := by
  decide +kernel
def t128029 : CertTree := (.branch false t164904 [(2,t164905),(3,t164906)])
theorem t128029_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,9,8,11,2,5] [] [] t128029 = true := by
  dsimp only [t128029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164904_ok,t164905_ok,t164906_ok]
  decide +kernel
def t128028 : CertTree := (.branch false t164901 [(2,t164902),(8,t164903)])
theorem t128028_ok : checkTreeNode 12 85 12 [1,3,0,11,10,6,9,8,0,2,5] [] [] t128028 = true := by
  dsimp only [t128028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164901_ok,t164902_ok,t164903_ok]
  decide +kernel
def t128027 : CertTree := (.conflictDup 0 3 5 7)
theorem t128027_ok : checkTreeNode 12 85 12 [1,3,11,0,10,6,9,8,0,2,5] [] [] t128027 = true := by
  decide +kernel
def t128026 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128026_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,9,8,0,2,5] [11] [] t128026 = true := by
  decide +kernel
def t128025 : CertTree := (.branch false t164898 [(2,t164899),(4,t164900)])
theorem t128025_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,9,8,11,2,5] [] [] t128025 = true := by
  dsimp only [t128025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164898_ok,t164899_ok,t164900_ok]
  decide +kernel
def t128024 : CertTree := (.conflictDup 4 6 6 8)
theorem t128024_ok : checkTreeNode 12 85 12 [1,3,0,10,11,6,9,8,0,2,5] [] [] t128024 = true := by
  decide +kernel
def t128023 : CertTree := (.conflictDup 0 3 5 7)
theorem t128023_ok : checkTreeNode 12 85 12 [1,3,11,10,0,6,9,8,0,2,5] [] [] t128023 = true := by
  decide +kernel
def t128022 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128022_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,9,8,0,2,5] [11] [] t128022 = true := by
  decide +kernel
def t128021 : CertTree := (.conflictDup 1 3 8 10)
theorem t128021_ok : checkTreeNode 12 85 12 [1,3,10,0,0,6,9,8,11,2,5] [] [] t128021 = true := by
  decide +kernel
def t128020 : CertTree := (.conflictDup 4 6 6 8)
theorem t128020_ok : checkTreeNode 12 85 12 [1,3,10,0,11,6,9,8,0,2,5] [] [] t128020 = true := by
  decide +kernel
def t128019 : CertTree := (.branch false t164895 [(4,t164896),(8,t164897)])
theorem t128019_ok : checkTreeNode 12 85 12 [1,3,10,11,0,6,9,8,0,2,5] [] [] t128019 = true := by
  dsimp only [t128019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164895_ok,t164896_ok,t164897_ok]
  decide +kernel
def t128018 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t128018_ok : checkTreeNode 12 85 12 [1,3,10,0,0,6,9,8,0,2,5] [11] [] t128018 = true := by
  decide +kernel
def t128017 : CertTree := (.conflictDup 5 7 8 11)
theorem t128017_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,11,8,10,2,5] [] [] t128017 = true := by
  decide +kernel
def t128016 : CertTree := (.conflictDup 3 5 7 10)
theorem t128016_ok : checkTreeNode 12 85 12 [1,3,0,11,9,6,0,8,10,2,5] [] [] t128016 = true := by
  decide +kernel
def t128015 : CertTree := (.conflictDup 0 3 4 6)
theorem t128015_ok : checkTreeNode 12 85 12 [1,3,11,0,9,6,0,8,10,2,5] [] [] t128015 = true := by
  decide +kernel
def t128014 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t128014_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,0,8,10,2,5] [11] [] t128014 = true := by
  decide +kernel
def t128013 : CertTree := (.conflictDup 6 8 8 11)
theorem t128013_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,10,8,11,2,5] [] [] t128013 = true := by
  decide +kernel
def t128012 : CertTree := (.branch false t164892 [(2,t164893),(8,t164894)])
theorem t128012_ok : checkTreeNode 12 85 12 [1,3,0,11,9,6,10,8,0,2,5] [] [] t128012 = true := by
  dsimp only [t128012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164892_ok,t164893_ok,t164894_ok]
  decide +kernel
def t128011 : CertTree := (.conflictDup 0 3 4 6)
theorem t128011_ok : checkTreeNode 12 85 12 [1,3,11,0,9,6,10,8,0,2,5] [] [] t128011 = true := by
  decide +kernel
def t128010 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128010_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,10,8,0,2,5] [11] [] t128010 = true := by
  decide +kernel
def t128009 : CertTree := (.conflictDup 3 5 7 9)
theorem t128009_ok : checkTreeNode 12 85 12 [1,3,0,10,9,6,0,8,11,2,5] [] [] t128009 = true := by
  decide +kernel
def t128008 : CertTree := (.conflictDup 3 5 6 8)
theorem t128008_ok : checkTreeNode 12 85 12 [1,3,0,10,9,6,11,8,0,2,5] [] [] t128008 = true := by
  decide +kernel
def t128007 : CertTree := (.conflictDup 0 3 4 6)
theorem t128007_ok : checkTreeNode 12 85 12 [1,3,11,10,9,6,0,8,0,2,5] [] [] t128007 = true := by
  decide +kernel
def t128006 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128006_ok : checkTreeNode 12 85 12 [1,3,0,10,9,6,0,8,0,2,5] [11] [] t128006 = true := by
  decide +kernel
def t128005 : CertTree := (.conflictDup 1 3 8 10)
theorem t128005_ok : checkTreeNode 12 85 12 [1,3,10,0,9,6,0,8,11,2,5] [] [] t128005 = true := by
  decide +kernel
def t128004 : CertTree := (.branch false t164889 [(3,t164890),(8,t164891)])
theorem t128004_ok : checkTreeNode 12 85 12 [1,3,10,0,9,6,11,8,0,2,5] [] [] t128004 = true := by
  dsimp only [t128004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164889_ok,t164890_ok,t164891_ok]
  decide +kernel
def t128003 : CertTree := (.branch false t164886 [(6,t164887),(8,t164888)])
theorem t128003_ok : checkTreeNode 12 85 12 [1,3,10,11,9,6,0,8,0,2,5] [] [] t128003 = true := by
  dsimp only [t128003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164886_ok,t164887_ok,t164888_ok]
  decide +kernel
def t128002 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128002_ok : checkTreeNode 12 85 12 [1,3,10,0,9,6,0,8,0,2,5] [11] [] t128002 = true := by
  decide +kernel
def t128001 : CertTree := (.conflictDup 5 7 8 11)
theorem t128001_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,11,8,10,2,5] [] [] t128001 = true := by
  decide +kernel
def t128000 : CertTree := (.conflictDup 4 6 8 11)
theorem t128000_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,0,8,10,2,5] [] [] t128000 = true := by
  decide +kernel
def t127999 : CertTree := (.conflictDup 2 4 7 10)
theorem t127999_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,0,8,10,2,5] [] [] t127999 = true := by
  decide +kernel
def t127998 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t127998_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,0,8,10,2,5] [11] [] t127998 = true := by
  decide +kernel
def t127997 : CertTree := (.conflictDup 6 8 8 11)
theorem t127997_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,10,8,11,2,5] [] [] t127997 = true := by
  decide +kernel
def t127996 : CertTree := (.branch false t164883 [(2,t164884),(8,t164885)])
theorem t127996_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,10,8,0,2,5] [] [] t127996 = true := by
  dsimp only [t127996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164883_ok,t164884_ok,t164885_ok]
  decide +kernel
def t127995 : CertTree := (.conflictDup 0 4 5 8)
theorem t127995_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,10,8,0,2,5] [] [] t127995 = true := by
  decide +kernel
def t127994 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127994_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,10,8,0,2,5] [11] [] t127994 = true := by
  decide +kernel
def t127993 : CertTree := (.conflictDup 3 5 7 9)
theorem t127993_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,0,8,11,2,5] [] [] t127993 = true := by
  decide +kernel
def t127992 : CertTree := (.conflictDup 3 5 6 8)
theorem t127992_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,11,8,0,2,5] [] [] t127992 = true := by
  decide +kernel
def t127991 : CertTree := (.branch false t164880 [(6,t164881),(8,t164882)])
theorem t127991_ok : checkTreeNode 12 85 12 [1,3,11,9,10,6,0,8,0,2,5] [] [] t127991 = true := by
  dsimp only [t127991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164880_ok,t164881_ok,t164882_ok]
  decide +kernel
def t127990 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127990_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,0,8,0,2,5] [11] [] t127990 = true := by
  decide +kernel
def t127989 : CertTree := (.conflictDup 1 3 8 10)
theorem t127989_ok : checkTreeNode 12 85 12 [1,3,10,9,0,6,0,8,11,2,5] [] [] t127989 = true := by
  decide +kernel
def t127988 : CertTree := (.conflictDup 2 4 6 8)
theorem t127988_ok : checkTreeNode 12 85 12 [1,3,10,9,0,6,11,8,0,2,5] [] [] t127988 = true := by
  decide +kernel
def t127987 : CertTree := (.branch false t164877 [(6,t164878),(8,t164879)])
theorem t127987_ok : checkTreeNode 12 85 12 [1,3,10,9,11,6,0,8,0,2,5] [] [] t127987 = true := by
  dsimp only [t127987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164877_ok,t164878_ok,t164879_ok]
  decide +kernel
def t127986 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t127986_ok : checkTreeNode 12 85 12 [1,3,10,9,0,6,0,8,0,2,5] [11] [] t127986 = true := by
  decide +kernel
def t127985 : CertTree := (.conflictDup 6 8 8 11)
theorem t127985_ok : checkTreeNode 12 85 12 [1,3,9,0,0,6,10,8,11,2,5] [] [] t127985 = true := by
  decide +kernel
def t127984 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t127984_ok : checkTreeNode 12 85 12 [1,3,9,0,11,6,10,8,0,2,5] [] [] t127984 = true := by
  decide +kernel
def t127983 : CertTree := (.conflictDup 0 4 5 8)
theorem t127983_ok : checkTreeNode 12 85 12 [1,3,9,11,0,6,10,8,0,2,5] [] [] t127983 = true := by
  decide +kernel
def t127982 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t127982_ok : checkTreeNode 12 85 12 [1,3,9,0,0,6,10,8,0,2,5] [11] [] t127982 = true := by
  decide +kernel
def t127981 : CertTree := (.conflictDup 0 3 8 10)
theorem t127981_ok : checkTreeNode 12 85 12 [1,3,9,0,10,6,0,8,11,2,5] [] [] t127981 = true := by
  decide +kernel
def t127980 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t127980_ok : checkTreeNode 12 85 12 [1,3,9,0,10,6,11,8,0,2,5] [] [] t127980 = true := by
  decide +kernel
def t127979 : CertTree := (.advance 1 3 t164876)
theorem t127979_ok : checkTreeNode 12 85 12 [1,3,9,11,10,6,0,8,0,2,5] [] [] t127979 = true := by
  dsimp only [t127979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164876_ok]
  decide +kernel
def t127978 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t127978_ok : checkTreeNode 12 85 12 [1,3,9,0,10,6,0,8,0,2,5] [11] [] t127978 = true := by
  decide +kernel
def t127977 : CertTree := (.conflictDup 0 3 8 10)
theorem t127977_ok : checkTreeNode 12 85 12 [1,3,9,10,0,6,0,8,11,2,5] [] [] t127977 = true := by
  decide +kernel
def t127976 : CertTree := (.conflictDup 2 4 6 8)
theorem t127976_ok : checkTreeNode 12 85 12 [1,3,9,10,0,6,11,8,0,2,5] [] [] t127976 = true := by
  decide +kernel
def t127975 : CertTree := (.advance 1 3 t164875)
theorem t127975_ok : checkTreeNode 12 85 12 [1,3,9,10,11,6,0,8,0,2,5] [] [] t127975 = true := by
  dsimp only [t127975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164875_ok]
  decide +kernel
def t127974 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t127974_ok : checkTreeNode 12 85 12 [1,3,9,10,0,6,0,8,0,2,5] [11] [] t127974 = true := by
  decide +kernel
def t90747 : CertTree := (.conflictDup 6 8 8 11)
theorem t90747_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,10,9,2,5] [] [] t90747 = true := by
  decide +kernel
def t90746 : CertTree := (.conflictDup 5 7 8 11)
theorem t90746_ok : checkTreeNode 12 85 11 [1,3,0,8,0,10,6,0,9,2,5] [] [] t90746 = true := by
  decide +kernel
def t90745 : CertTree := (.advance 8 10 t128067)
theorem t90745_ok : checkTreeNode 12 85 11 [1,3,0,8,10,0,6,0,9,2,5] [] [] t90745 = true := by
  dsimp only [t90745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128067_ok]
  decide +kernel
def t90744 : CertTree := (.dual 8 [(1,p 0x4c941c79a2948),(1,p 0x44841c79a2948),(1,p 0x44841c7962948)] [])
theorem t90744_ok : checkTreeNode 12 85 11 [1,3,10,8,0,0,6,0,9,2,5] [] [] t90744 = true := by
  decide +kernel
def t90743 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t90743_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,0,9,2,5] [10] [] t90743 = true := by
  decide +kernel
def t90742 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t90742_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,9,10,2,5] [] [] t90742 = true := by
  decide +kernel
def t90741 : CertTree := (.branch false t128063 [(2,t128064),(4,t128065),(8,t128066)])
theorem t90741_ok : checkTreeNode 12 85 11 [1,3,0,8,0,10,6,9,0,2,5] [] [] t90741 = true := by
  dsimp only [t90741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128063_ok,t128064_ok,t128065_ok,t128066_ok]
  decide +kernel
def t90740 : CertTree := (.branch false t128059 [(2,t128060),(5,t128061),(8,t128062)])
theorem t90740_ok : checkTreeNode 12 85 11 [1,3,0,8,10,0,6,9,0,2,5] [] [] t90740 = true := by
  dsimp only [t90740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128059_ok,t128060_ok,t128061_ok,t128062_ok]
  decide +kernel
def t90739 : CertTree := (.branch false t128055 [(4,t128056),(5,t128057),(8,t128058)])
theorem t90739_ok : checkTreeNode 12 85 11 [1,3,10,8,0,0,6,9,0,2,5] [] [] t90739 = true := by
  dsimp only [t90739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128055_ok,t128056_ok,t128057_ok,t128058_ok]
  decide +kernel
def t90738 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90738_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,9,0,2,5] [10] [] t90738 = true := by
  decide +kernel
def t90737 : CertTree := (.branch false t128051 [(2,t128052),(4,t128053),(7,t128054)])
theorem t90737_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,6,0,10,2,5] [] [] t90737 = true := by
  dsimp only [t90737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128051_ok,t128052_ok,t128053_ok,t128054_ok]
  decide +kernel
def t90736 : CertTree := (.branch false t128047 [(2,t128048),(4,t128049),(8,t128050)])
theorem t90736_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,6,10,0,2,5] [] [] t90736 = true := by
  dsimp only [t90736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128047_ok,t128048_ok,t128049_ok,t128050_ok]
  decide +kernel
def t90735 : CertTree := (.branch false t128043 [(2,t128044),(7,t128045),(8,t128046)])
theorem t90735_ok : checkTreeNode 12 85 11 [1,3,0,8,10,9,6,0,0,2,5] [] [] t90735 = true := by
  dsimp only [t90735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128043_ok,t128044_ok,t128045_ok,t128046_ok]
  decide +kernel
def t90734 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t90734_ok : checkTreeNode 12 85 11 [1,3,10,8,0,9,6,0,0,2,5] [] [] t90734 = true := by
  decide +kernel
def t90733 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t90733_ok : checkTreeNode 12 85 11 [1,3,0,8,0,9,6,0,0,2,5] [10] [] t90733 = true := by
  decide +kernel
def t90732 : CertTree := (.conflictDup 3 5 8 11)
theorem t90732_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,6,0,10,2,5] [] [] t90732 = true := by
  decide +kernel
def t90731 : CertTree := (.branch false t128039 [(2,t128040),(5,t128041),(8,t128042)])
theorem t90731_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,6,10,0,2,5] [] [] t90731 = true := by
  dsimp only [t90731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128039_ok,t128040_ok,t128041_ok,t128042_ok]
  decide +kernel
def t90730 : CertTree := (.branch false t128035 [(2,t128036),(7,t128037),(8,t128038)])
theorem t90730_ok : checkTreeNode 12 85 11 [1,3,0,8,9,10,6,0,0,2,5] [] [] t90730 = true := by
  dsimp only [t90730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128035_ok,t128036_ok,t128037_ok,t128038_ok]
  decide +kernel
def t90729 : CertTree := (.dual 3 [(1,p 0x5d121071e318a)] [])
theorem t90729_ok : checkTreeNode 12 85 11 [1,3,10,8,9,0,6,0,0,2,5] [] [] t90729 = true := by
  decide +kernel
def t90728 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t90728_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,6,0,0,2,5] [10] [] t90728 = true := by
  decide +kernel
def t90727 : CertTree := (.branch false t128030 [(2,t128031),(4,t128032),(6,t128033),(7,t128034)])
theorem t90727_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,0,0,8,2,5] [] [] t90727 = true := by
  dsimp only [t90727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128030_ok,t128031_ok,t128032_ok,t128033_ok,t128034_ok]
  decide +kernel
def t90726 : CertTree := (.conflictDup 6 8 8 11)
theorem t90726_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,9,8,10,2,5] [] [] t90726 = true := by
  decide +kernel
def t90725 : CertTree := (.branch false t128026 [(2,t128027),(3,t128028),(8,t128029)])
theorem t90725_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,9,8,0,2,5] [] [] t90725 = true := by
  dsimp only [t90725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128026_ok,t128027_ok,t128028_ok,t128029_ok]
  decide +kernel
def t90724 : CertTree := (.branch false t128022 [(2,t128023),(4,t128024),(8,t128025)])
theorem t90724_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,9,8,0,2,5] [] [] t90724 = true := by
  dsimp only [t90724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128022_ok,t128023_ok,t128024_ok,t128025_ok]
  decide +kernel
def t90723 : CertTree := (.branch false t128018 [(3,t128019),(4,t128020),(8,t128021)])
theorem t90723_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,9,8,0,2,5] [] [] t90723 = true := by
  dsimp only [t90723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128018_ok,t128019_ok,t128020_ok,t128021_ok]
  decide +kernel
def t90722 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90722_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,9,8,0,2,5] [10] [] t90722 = true := by
  decide +kernel
def t90721 : CertTree := (.branch false t128014 [(2,t128015),(3,t128016),(6,t128017)])
theorem t90721_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,0,8,10,2,5] [] [] t90721 = true := by
  dsimp only [t90721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128014_ok,t128015_ok,t128016_ok,t128017_ok]
  decide +kernel
def t90720 : CertTree := (.branch false t128010 [(2,t128011),(3,t128012),(8,t128013)])
theorem t90720_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,10,8,0,2,5] [] [] t90720 = true := by
  dsimp only [t90720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128010_ok,t128011_ok,t128012_ok,t128013_ok]
  decide +kernel
def t90719 : CertTree := (.branch false t128006 [(2,t128007),(6,t128008),(8,t128009)])
theorem t90719_ok : checkTreeNode 12 85 11 [1,3,0,10,9,6,0,8,0,2,5] [] [] t90719 = true := by
  dsimp only [t90719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128006_ok,t128007_ok,t128008_ok,t128009_ok]
  decide +kernel
def t90718 : CertTree := (.branch false t128002 [(3,t128003),(6,t128004),(8,t128005)])
theorem t90718_ok : checkTreeNode 12 85 11 [1,3,10,0,9,6,0,8,0,2,5] [] [] t90718 = true := by
  dsimp only [t90718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128002_ok,t128003_ok,t128004_ok,t128005_ok]
  decide +kernel
def t90717 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90717_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,0,8,0,2,5] [10] [] t90717 = true := by
  decide +kernel
def t90716 : CertTree := (.branch false t127998 [(2,t127999),(4,t128000),(6,t128001)])
theorem t90716_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,0,8,10,2,5] [] [] t90716 = true := by
  dsimp only [t90716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127998_ok,t127999_ok,t128000_ok,t128001_ok]
  decide +kernel
def t90715 : CertTree := (.branch false t127994 [(2,t127995),(4,t127996),(8,t127997)])
theorem t90715_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,10,8,0,2,5] [] [] t90715 = true := by
  dsimp only [t90715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127994_ok,t127995_ok,t127996_ok,t127997_ok]
  decide +kernel
def t90714 : CertTree := (.branch false t127990 [(2,t127991),(6,t127992),(8,t127993)])
theorem t90714_ok : checkTreeNode 12 85 11 [1,3,0,9,10,6,0,8,0,2,5] [] [] t90714 = true := by
  dsimp only [t90714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127990_ok,t127991_ok,t127992_ok,t127993_ok]
  decide +kernel
def t90713 : CertTree := (.branch false t127986 [(4,t127987),(6,t127988),(8,t127989)])
theorem t90713_ok : checkTreeNode 12 85 11 [1,3,10,9,0,6,0,8,0,2,5] [] [] t90713 = true := by
  dsimp only [t90713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127986_ok,t127987_ok,t127988_ok,t127989_ok]
  decide +kernel
def t90712 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90712_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,0,8,0,2,5] [10] [] t90712 = true := by
  decide +kernel
def t90711 : CertTree := (.conflictDup 1 3 8 10)
theorem t90711_ok : checkTreeNode 12 85 11 [1,3,9,0,0,6,0,8,10,2,5] [] [] t90711 = true := by
  decide +kernel
def t90710 : CertTree := (.branch false t127982 [(3,t127983),(4,t127984),(8,t127985)])
theorem t90710_ok : checkTreeNode 12 85 11 [1,3,9,0,0,6,10,8,0,2,5] [] [] t90710 = true := by
  dsimp only [t90710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127982_ok,t127983_ok,t127984_ok,t127985_ok]
  decide +kernel
def t90709 : CertTree := (.branch false t127978 [(3,t127979),(6,t127980),(8,t127981)])
theorem t90709_ok : checkTreeNode 12 85 11 [1,3,9,0,10,6,0,8,0,2,5] [] [] t90709 = true := by
  dsimp only [t90709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127978_ok,t127979_ok,t127980_ok,t127981_ok]
  decide +kernel
def t90708 : CertTree := (.branch false t127974 [(4,t127975),(6,t127976),(8,t127977)])
theorem t90708_ok : checkTreeNode 12 85 11 [1,3,9,10,0,6,0,8,0,2,5] [] [] t90708 = true := by
  dsimp only [t90708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127974_ok,t127975_ok,t127976_ok,t127977_ok]
  decide +kernel
def t90707 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t90707_ok : checkTreeNode 12 85 11 [1,3,9,0,0,6,0,8,0,2,5] [10] [] t90707 = true := by
  decide +kernel
def t54521 : CertTree := (.branch false t90743 [(2,t90744),(4,t90745),(5,t90746),(7,t90747)])
theorem t54521_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,6,0,9,2,5] [] [] t54521 = true := by
  dsimp only [t54521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90743_ok,t90744_ok,t90745_ok,t90746_ok,t90747_ok]
  decide +kernel
def t54520 : CertTree := (.branch false t90738 [(2,t90739),(4,t90740),(5,t90741),(8,t90742)])
theorem t54520_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,6,9,0,2,5] [] [] t54520 = true := by
  dsimp only [t54520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90738_ok,t90739_ok,t90740_ok,t90741_ok,t90742_ok]
  decide +kernel
def t54519 : CertTree := (.branch false t90733 [(2,t90734),(4,t90735),(7,t90736),(8,t90737)])
theorem t54519_ok : checkTreeNode 12 85 10 [1,3,0,8,0,9,6,0,0,2,5] [] [] t54519 = true := by
  dsimp only [t54519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90733_ok,t90734_ok,t90735_ok,t90736_ok,t90737_ok]
  decide +kernel
def t54518 : CertTree := (.branch false t90728 [(2,t90729),(5,t90730),(7,t90731),(8,t90732)])
theorem t54518_ok : checkTreeNode 12 85 10 [1,3,0,8,9,0,6,0,0,2,5] [] [] t54518 = true := by
  dsimp only [t54518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90728_ok,t90729_ok,t90730_ok,t90731_ok,t90732_ok]
  decide +kernel
def t54517 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t54517_ok : checkTreeNode 12 85 10 [1,3,9,8,0,0,6,0,0,2,5] [] [] t54517 = true := by
  decide +kernel
def t54516 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t54516_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,6,0,0,2,5] [9] [] t54516 = true := by
  decide +kernel
def t54515 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t54515_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,0,9,8,2,5] [] [] t54515 = true := by
  decide +kernel
def t54514 : CertTree := (.conflictDup 5 7 8 11)
theorem t54514_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,9,0,8,2,5] [] [] t54514 = true := by
  decide +kernel
def t54513 : CertTree := (.conflictDup 4 6 8 11)
theorem t54513_ok : checkTreeNode 12 85 10 [1,3,0,0,9,6,0,0,8,2,5] [] [] t54513 = true := by
  decide +kernel
def t54512 : CertTree := (.advance 8 10 t90727)
theorem t54512_ok : checkTreeNode 12 85 10 [1,3,0,9,0,6,0,0,8,2,5] [] [] t54512 = true := by
  dsimp only [t54512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90727_ok]
  decide +kernel
def t54511 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t54511_ok : checkTreeNode 12 85 10 [1,3,9,0,0,6,0,0,8,2,5] [] [] t54511 = true := by
  decide +kernel
def t54510 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t54510_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,0,0,8,2,5] [9] [] t54510 = true := by
  decide +kernel
def t54509 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t54509_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,0,8,9,2,5] [] [] t54509 = true := by
  decide +kernel
def t54508 : CertTree := (.branch false t90722 [(2,t90723),(3,t90724),(4,t90725),(8,t90726)])
theorem t54508_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,9,8,0,2,5] [] [] t54508 = true := by
  dsimp only [t54508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90722_ok,t90723_ok,t90724_ok,t90725_ok,t90726_ok]
  decide +kernel
def t54507 : CertTree := (.branch false t90717 [(2,t90718),(3,t90719),(6,t90720),(8,t90721)])
theorem t54507_ok : checkTreeNode 12 85 10 [1,3,0,0,9,6,0,8,0,2,5] [] [] t54507 = true := by
  dsimp only [t54507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90717_ok,t90718_ok,t90719_ok,t90720_ok,t90721_ok]
  decide +kernel
def t54506 : CertTree := (.branch false t90712 [(2,t90713),(4,t90714),(6,t90715),(8,t90716)])
theorem t54506_ok : checkTreeNode 12 85 10 [1,3,0,9,0,6,0,8,0,2,5] [] [] t54506 = true := by
  dsimp only [t54506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90712_ok,t90713_ok,t90714_ok,t90715_ok,t90716_ok]
  decide +kernel
def t54505 : CertTree := (.branch false t90707 [(3,t90708),(4,t90709),(6,t90710),(8,t90711)])
theorem t54505_ok : checkTreeNode 12 85 10 [1,3,9,0,0,6,0,8,0,2,5] [] [] t54505 = true := by
  dsimp only [t54505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90707_ok,t90708_ok,t90709_ok,t90710_ok,t90711_ok]
  decide +kernel
def t54504 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t54504_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,0,8,0,2,5] [9] [] t54504 = true := by
  decide +kernel
def t29070 : CertTree := (.branch false t54516 [(2,t54517),(4,t54518),(5,t54519),(7,t54520),(8,t54521)])
theorem t29070_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,6,0,0,2,5] [] [] t29070 = true := by
  dsimp only [t29070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54516_ok,t54517_ok,t54518_ok,t54519_ok,t54520_ok,t54521_ok]
  decide +kernel
def t29069 : CertTree := (.dual 2 [(1,p 0x5484206962108),(1,p 0x84206962108)] [])
theorem t29069_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,6,0,0,2,5] [] [] t29069 = true := by
  decide +kernel
def t29068 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t29068_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,6,0,0,2,5] [8] [] t29068 = true := by
  decide +kernel
def t29067 : CertTree := (.branch false t54510 [(2,t54511),(3,t54512),(4,t54513),(6,t54514),(7,t54515)])
theorem t29067_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,0,8,2,5] [] [] t29067 = true := by
  dsimp only [t29067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54510_ok,t54511_ok,t54512_ok,t54513_ok,t54514_ok,t54515_ok]
  decide +kernel
def t29066 : CertTree := (.branch false t54504 [(2,t54505),(3,t54506),(4,t54507),(6,t54508),(8,t54509)])
theorem t29066_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,8,0,2,5] [] [] t29066 = true := by
  dsimp only [t29066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54504_ok,t54505_ok,t54506_ok,t54507_ok,t54508_ok,t54509_ok]
  decide +kernel
end Pure12L85
