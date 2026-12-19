import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199432 : CertTree := (.conflictDup 5 7 8 10)
theorem t199432_ok : checkTreeNode 12 85 14 [3,1,0,5,7,13,6,9,11,8,2] [] [] t199432 = true := by
  decide +kernel
def t199431 : CertTree := (.conflictDup 1 4 8 10)
theorem t199431_ok : checkTreeNode 12 85 14 [3,1,13,5,7,0,6,9,11,8,2] [] [] t199431 = true := by
  decide +kernel
def t199430 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199430_ok : checkTreeNode 12 85 14 [3,1,0,5,7,0,6,9,11,8,2] [13] [] t199430 = true := by
  decide +kernel
def t199429 : CertTree := (.conflictDup 3 6 8 11)
theorem t199429_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,6,9,13,8,2] [] [] t199429 = true := by
  decide +kernel
def t199428 : CertTree := (.conflictDup 1 5 5 8)
theorem t199428_ok : checkTreeNode 12 85 14 [3,1,13,5,7,11,6,9,0,8,2] [] [] t199428 = true := by
  decide +kernel
def t199427 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199427_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,6,9,0,8,2] [13] [] t199427 = true := by
  decide +kernel
def t199426 : CertTree := (.conflictDup 3 6 8 10)
theorem t199426_ok : checkTreeNode 12 85 14 [3,1,0,5,7,9,6,11,13,8,2] [] [] t199426 = true := by
  decide +kernel
def t199425 : CertTree := (.conflictDup 0 3 6 8)
theorem t199425_ok : checkTreeNode 12 85 14 [3,1,13,5,7,9,6,11,0,8,2] [] [] t199425 = true := by
  decide +kernel
def t199424 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199424_ok : checkTreeNode 12 85 14 [3,1,0,5,7,9,6,11,0,8,2] [13] [] t199424 = true := by
  decide +kernel
def t181964 : CertTree := (.conflictDup 5 7 7 9)
theorem t181964_ok : checkTreeNode 12 85 13 [3,1,0,5,11,12,6,8,10,7,2] [] [] t181964 = true := by
  decide +kernel
def t181963 : CertTree := (.conflictDup 2 4 8 10)
theorem t181963_ok : checkTreeNode 12 85 13 [3,1,12,5,11,0,6,8,10,7,2] [] [] t181963 = true := by
  decide +kernel
def t181962 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181962_ok : checkTreeNode 12 85 13 [3,1,0,5,11,0,6,8,10,7,2] [12] [] t181962 = true := by
  decide +kernel
def t181961 : CertTree := (.conflictDup 4 7 7 11)
theorem t181961_ok : checkTreeNode 12 85 13 [3,1,0,5,12,10,6,8,11,7,2] [] [] t181961 = true := by
  decide +kernel
def t181960 : CertTree := (.conflictDup 1 4 8 10)
theorem t181960_ok : checkTreeNode 12 85 13 [3,1,12,5,0,10,6,8,11,7,2] [] [] t181960 = true := by
  decide +kernel
def t181959 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181959_ok : checkTreeNode 12 85 13 [3,1,0,5,0,10,6,8,11,7,2] [12] [] t181959 = true := by
  decide +kernel
def t181958 : CertTree := (.conflictDup 5 7 8 10)
theorem t181958_ok : checkTreeNode 12 85 13 [3,1,0,5,10,12,6,8,11,7,2] [] [] t181958 = true := by
  decide +kernel
def t181957 : CertTree := (.conflictDup 1 4 8 10)
theorem t181957_ok : checkTreeNode 12 85 13 [3,1,12,5,10,0,6,8,11,7,2] [] [] t181957 = true := by
  decide +kernel
def t181956 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181956_ok : checkTreeNode 12 85 13 [3,1,0,5,10,0,6,8,11,7,2] [12] [] t181956 = true := by
  decide +kernel
def t181955 : CertTree := (.conflictDup 4 6 8 11)
theorem t181955_ok : checkTreeNode 12 85 13 [3,1,0,5,10,11,6,8,12,7,2] [] [] t181955 = true := by
  decide +kernel
def t181954 : CertTree := (.conflictDup 2 4 5 7)
theorem t181954_ok : checkTreeNode 12 85 13 [3,1,12,5,10,11,6,8,0,7,2] [] [] t181954 = true := by
  decide +kernel
def t181953 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181953_ok : checkTreeNode 12 85 13 [3,1,0,5,10,11,6,8,0,7,2] [12] [] t181953 = true := by
  decide +kernel
def t181952 : CertTree := (.conflictDup 4 6 8 11)
theorem t181952_ok : checkTreeNode 12 85 13 [3,1,0,5,12,8,6,10,11,7,2] [] [] t181952 = true := by
  decide +kernel
def t181951 : CertTree := (.conflictDup 1 4 8 10)
theorem t181951_ok : checkTreeNode 12 85 13 [3,1,12,5,0,8,6,10,11,7,2] [] [] t181951 = true := by
  decide +kernel
def t181950 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181950_ok : checkTreeNode 12 85 13 [3,1,0,5,0,8,6,10,11,7,2] [12] [] t181950 = true := by
  decide +kernel
def t181949 : CertTree := (.conflictDup 3 6 7 9)
theorem t181949_ok : checkTreeNode 12 85 13 [3,1,0,5,10,8,6,11,12,7,2] [] [] t181949 = true := by
  decide +kernel
def t181948 : CertTree := (.conflictDup 2 4 6 8)
theorem t181948_ok : checkTreeNode 12 85 13 [3,1,12,5,10,8,6,11,0,7,2] [] [] t181948 = true := by
  decide +kernel
def t181947 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181947_ok : checkTreeNode 12 85 13 [3,1,0,5,10,8,6,11,0,7,2] [12] [] t181947 = true := by
  decide +kernel
def t181946 : CertTree := (.conflictDup 4 6 8 11)
theorem t181946_ok : checkTreeNode 12 85 13 [3,1,0,5,8,12,6,10,11,7,2] [] [] t181946 = true := by
  decide +kernel
def t181945 : CertTree := (.conflictDup 1 4 8 10)
theorem t181945_ok : checkTreeNode 12 85 13 [3,1,12,5,8,0,6,10,11,7,2] [] [] t181945 = true := by
  decide +kernel
def t181944 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181944_ok : checkTreeNode 12 85 13 [3,1,0,5,8,0,6,10,11,7,2] [12] [] t181944 = true := by
  decide +kernel
def t181943 : CertTree := (.conflictDup 4 6 8 10)
theorem t181943_ok : checkTreeNode 12 85 13 [3,1,0,5,8,11,6,10,12,7,2] [] [] t181943 = true := by
  decide +kernel
def t181942 : CertTree := (.conflictDup 0 3 6 8)
theorem t181942_ok : checkTreeNode 12 85 13 [3,1,12,5,8,11,6,10,0,7,2] [] [] t181942 = true := by
  decide +kernel
def t181941 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181941_ok : checkTreeNode 12 85 13 [3,1,0,5,8,11,6,10,0,7,2] [12] [] t181941 = true := by
  decide +kernel
def t181940 : CertTree := (.conflictDup 3 6 7 9)
theorem t181940_ok : checkTreeNode 12 85 13 [3,1,0,5,8,10,6,11,12,7,2] [] [] t181940 = true := by
  decide +kernel
def t181939 : CertTree := (.conflictDup 2 4 6 8)
theorem t181939_ok : checkTreeNode 12 85 13 [3,1,12,5,8,10,6,11,0,7,2] [] [] t181939 = true := by
  decide +kernel
def t181938 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181938_ok : checkTreeNode 12 85 13 [3,1,0,5,8,10,6,11,0,7,2] [12] [] t181938 = true := by
  decide +kernel
def t181937 : CertTree := (.conflictDup 4 6 8 11)
theorem t181937_ok : checkTreeNode 12 85 13 [3,1,0,5,12,9,6,7,11,8,2] [] [] t181937 = true := by
  decide +kernel
def t181936 : CertTree := (.conflictDup 0 4 8 11)
theorem t181936_ok : checkTreeNode 12 85 13 [3,1,12,5,0,9,6,7,11,8,2] [] [] t181936 = true := by
  decide +kernel
def t181935 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181935_ok : checkTreeNode 12 85 13 [3,1,0,5,0,9,6,7,11,8,2] [12] [] t181935 = true := by
  decide +kernel
def t181934 : CertTree := (.conflictDup 5 8 8 11)
theorem t181934_ok : checkTreeNode 12 85 13 [3,1,0,5,11,9,6,7,12,8,2] [] [] t181934 = true := by
  decide +kernel
def t181933 : CertTree := (.conflictDup 1 3 6 8)
theorem t181933_ok : checkTreeNode 12 85 13 [3,1,12,5,11,9,6,7,0,8,2] [] [] t181933 = true := by
  decide +kernel
def t181932 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181932_ok : checkTreeNode 12 85 13 [3,1,0,5,11,9,6,7,0,8,2] [12] [] t181932 = true := by
  decide +kernel
def t181931 : CertTree := (.conflictDup 4 6 8 10)
theorem t181931_ok : checkTreeNode 12 85 13 [3,1,0,5,9,11,6,7,12,8,2] [] [] t181931 = true := by
  decide +kernel
def t181930 : CertTree := (.conflictDup 1 3 6 8)
theorem t181930_ok : checkTreeNode 12 85 13 [3,1,12,5,9,11,6,7,0,8,2] [] [] t181930 = true := by
  decide +kernel
def t181929 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181929_ok : checkTreeNode 12 85 13 [3,1,0,5,9,11,6,7,0,8,2] [12] [] t181929 = true := by
  decide +kernel
def t181928 : CertTree := (.conflictDup 3 7 7 10)
theorem t181928_ok : checkTreeNode 12 85 13 [3,1,0,5,11,7,6,12,9,8,2] [] [] t181928 = true := by
  decide +kernel
def t181927 : CertTree := (.conflictDup 2 4 8 10)
theorem t181927_ok : checkTreeNode 12 85 13 [3,1,12,5,11,7,6,0,9,8,2] [] [] t181927 = true := by
  decide +kernel
def t181926 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181926_ok : checkTreeNode 12 85 13 [3,1,0,5,11,7,6,0,9,8,2] [12] [] t181926 = true := by
  decide +kernel
def t181925 : CertTree := (.conflictDup 4 6 8 10)
theorem t181925_ok : checkTreeNode 12 85 13 [3,1,0,5,12,7,6,9,11,8,2] [] [] t181925 = true := by
  decide +kernel
def t181924 : CertTree := (.conflictDup 0 4 8 11)
theorem t181924_ok : checkTreeNode 12 85 13 [3,1,12,5,0,7,6,9,11,8,2] [] [] t181924 = true := by
  decide +kernel
def t181923 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181923_ok : checkTreeNode 12 85 13 [3,1,0,5,0,7,6,9,11,8,2] [12] [] t181923 = true := by
  decide +kernel
def t181922 : CertTree := (.conflictDup 5 8 8 11)
theorem t181922_ok : checkTreeNode 12 85 13 [3,1,0,5,11,7,6,9,12,8,2] [] [] t181922 = true := by
  decide +kernel
def t181921 : CertTree := (.conflictDup 1 3 5 7)
theorem t181921_ok : checkTreeNode 12 85 13 [3,1,12,5,11,7,6,9,0,8,2] [] [] t181921 = true := by
  decide +kernel
def t181920 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181920_ok : checkTreeNode 12 85 13 [3,1,0,5,11,7,6,9,0,8,2] [12] [] t181920 = true := by
  decide +kernel
def t181919 : CertTree := (.conflictDup 4 7 8 11)
theorem t181919_ok : checkTreeNode 12 85 13 [3,1,0,5,9,7,6,11,12,8,2] [] [] t181919 = true := by
  decide +kernel
def t181918 : CertTree := (.conflictDup 2 4 6 8)
theorem t181918_ok : checkTreeNode 12 85 13 [3,1,12,5,9,7,6,11,0,8,2] [] [] t181918 = true := by
  decide +kernel
def t181917 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181917_ok : checkTreeNode 12 85 13 [3,1,0,5,9,7,6,11,0,8,2] [12] [] t181917 = true := by
  decide +kernel
def t181916 : CertTree := (.branch false t199430 [(2,t199431),(5,t199432)])
theorem t181916_ok : checkTreeNode 12 85 13 [3,1,0,5,7,0,6,9,11,8,2] [] [] t181916 = true := by
  dsimp only [t181916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199430_ok,t199431_ok,t199432_ok]
  decide +kernel
def t181915 : CertTree := (.branch false t199427 [(2,t199428),(8,t199429)])
theorem t181915_ok : checkTreeNode 12 85 13 [3,1,0,5,7,11,6,9,0,8,2] [] [] t181915 = true := by
  dsimp only [t181915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199427_ok,t199428_ok,t199429_ok]
  decide +kernel
def t181914 : CertTree := (.branch false t199424 [(2,t199425),(8,t199426)])
theorem t181914_ok : checkTreeNode 12 85 13 [3,1,0,5,7,9,6,11,0,8,2] [] [] t181914 = true := by
  dsimp only [t181914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199424_ok,t199425_ok,t199426_ok]
  decide +kernel
def t151493 : CertTree := (.conflictDup 5 7 8 11)
theorem t151493_ok : checkTreeNode 12 85 12 [3,1,0,5,0,11,6,10,8,7,2] [] [] t151493 = true := by
  decide +kernel
def t151492 : CertTree := (.conflictDup 3 5 6 8)
theorem t151492_ok : checkTreeNode 12 85 12 [3,1,0,5,11,0,6,10,8,7,2] [] [] t151492 = true := by
  decide +kernel
def t151491 : CertTree := (.conflictDup 1 4 8 11)
theorem t151491_ok : checkTreeNode 12 85 12 [3,1,11,5,0,0,6,10,8,7,2] [] [] t151491 = true := by
  decide +kernel
def t151490 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t151490_ok : checkTreeNode 12 85 12 [3,1,0,5,0,0,6,10,8,7,2] [11] [] t151490 = true := by
  decide +kernel
def t151489 : CertTree := (.conflictDup 6 8 8 11)
theorem t151489_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,6,11,8,7,2] [] [] t151489 = true := by
  decide +kernel
def t151488 : CertTree := (.conflictDup 3 5 5 7)
theorem t151488_ok : checkTreeNode 12 85 12 [3,1,0,5,11,10,6,0,8,7,2] [] [] t151488 = true := by
  decide +kernel
def t151487 : CertTree := (.conflictDup 1 4 8 11)
theorem t151487_ok : checkTreeNode 12 85 12 [3,1,11,5,0,10,6,0,8,7,2] [] [] t151487 = true := by
  decide +kernel
def t151486 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t151486_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,6,0,8,7,2] [11] [] t151486 = true := by
  decide +kernel
def t151485 : CertTree := (.conflictDup 5 7 8 10)
theorem t151485_ok : checkTreeNode 12 85 12 [3,1,0,5,0,11,6,8,10,7,2] [] [] t151485 = true := by
  decide +kernel
def t151484 : CertTree := (.branch false t181962 [(2,t181963),(5,t181964)])
theorem t151484_ok : checkTreeNode 12 85 12 [3,1,0,5,11,0,6,8,10,7,2] [] [] t151484 = true := by
  dsimp only [t151484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181962_ok,t181963_ok,t181964_ok]
  decide +kernel
def t151483 : CertTree := (.conflictDup 1 4 8 10)
theorem t151483_ok : checkTreeNode 12 85 12 [3,1,11,5,0,0,6,8,10,7,2] [] [] t151483 = true := by
  decide +kernel
def t151482 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t151482_ok : checkTreeNode 12 85 12 [3,1,0,5,0,0,6,8,10,7,2] [11] [] t151482 = true := by
  decide +kernel
def t151481 : CertTree := (.branch false t181959 [(2,t181960),(4,t181961)])
theorem t151481_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,6,8,11,7,2] [] [] t151481 = true := by
  dsimp only [t151481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181959_ok,t181960_ok,t181961_ok]
  decide +kernel
def t151480 : CertTree := (.conflictDup 3 5 5 7)
theorem t151480_ok : checkTreeNode 12 85 12 [3,1,0,5,11,10,6,8,0,7,2] [] [] t151480 = true := by
  decide +kernel
def t151479 : CertTree := (.conflictDup 2 4 5 7)
theorem t151479_ok : checkTreeNode 12 85 12 [3,1,11,5,0,10,6,8,0,7,2] [] [] t151479 = true := by
  decide +kernel
def t151478 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151478_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,6,8,0,7,2] [11] [] t151478 = true := by
  decide +kernel
def t151477 : CertTree := (.branch false t181956 [(2,t181957),(5,t181958)])
theorem t151477_ok : checkTreeNode 12 85 12 [3,1,0,5,10,0,6,8,11,7,2] [] [] t151477 = true := by
  dsimp only [t151477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181956_ok,t181957_ok,t181958_ok]
  decide +kernel
def t151476 : CertTree := (.branch false t181953 [(2,t181954),(8,t181955)])
theorem t151476_ok : checkTreeNode 12 85 12 [3,1,0,5,10,11,6,8,0,7,2] [] [] t151476 = true := by
  dsimp only [t151476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181953_ok,t181954_ok,t181955_ok]
  decide +kernel
def t151475 : CertTree := (.conflictDup 0 3 3 5)
theorem t151475_ok : checkTreeNode 12 85 12 [3,1,11,5,10,0,6,8,0,7,2] [] [] t151475 = true := by
  decide +kernel
def t151474 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151474_ok : checkTreeNode 12 85 12 [3,1,0,5,10,0,6,8,0,7,2] [11] [] t151474 = true := by
  decide +kernel
def t151473 : CertTree := (.conflictDup 6 8 8 10)
theorem t151473_ok : checkTreeNode 12 85 12 [3,1,0,5,0,8,6,11,10,7,2] [] [] t151473 = true := by
  decide +kernel
def t151472 : CertTree := (.conflictDup 4 6 8 11)
theorem t151472_ok : checkTreeNode 12 85 12 [3,1,0,5,11,8,6,0,10,7,2] [] [] t151472 = true := by
  decide +kernel
def t151471 : CertTree := (.conflictDup 1 4 8 10)
theorem t151471_ok : checkTreeNode 12 85 12 [3,1,11,5,0,8,6,0,10,7,2] [] [] t151471 = true := by
  decide +kernel
def t151470 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t151470_ok : checkTreeNode 12 85 12 [3,1,0,5,0,8,6,0,10,7,2] [11] [] t151470 = true := by
  decide +kernel
def t151469 : CertTree := (.branch false t181950 [(2,t181951),(4,t181952)])
theorem t151469_ok : checkTreeNode 12 85 12 [3,1,0,5,0,8,6,10,11,7,2] [] [] t151469 = true := by
  dsimp only [t151469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181950_ok,t181951_ok,t181952_ok]
  decide +kernel
def t151468 : CertTree := (.conflictDup 3 5 6 8)
theorem t151468_ok : checkTreeNode 12 85 12 [3,1,0,5,11,8,6,10,0,7,2] [] [] t151468 = true := by
  decide +kernel
def t151467 : CertTree := (.conflictDup 2 4 6 8)
theorem t151467_ok : checkTreeNode 12 85 12 [3,1,11,5,0,8,6,10,0,7,2] [] [] t151467 = true := by
  decide +kernel
def t151466 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151466_ok : checkTreeNode 12 85 12 [3,1,0,5,0,8,6,10,0,7,2] [11] [] t151466 = true := by
  decide +kernel
def t151465 : CertTree := (.conflictDup 4 6 8 10)
theorem t151465_ok : checkTreeNode 12 85 12 [3,1,0,5,10,8,6,0,11,7,2] [] [] t151465 = true := by
  decide +kernel
def t151464 : CertTree := (.branch false t181947 [(2,t181948),(8,t181949)])
theorem t151464_ok : checkTreeNode 12 85 12 [3,1,0,5,10,8,6,11,0,7,2] [] [] t151464 = true := by
  dsimp only [t151464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181947_ok,t181948_ok,t181949_ok]
  decide +kernel
def t151463 : CertTree := (.conflictDup 0 3 3 5)
theorem t151463_ok : checkTreeNode 12 85 12 [3,1,11,5,10,8,6,0,0,7,2] [] [] t151463 = true := by
  decide +kernel
def t151462 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151462_ok : checkTreeNode 12 85 12 [3,1,0,5,10,8,6,0,0,7,2] [11] [] t151462 = true := by
  decide +kernel
def t151461 : CertTree := (.conflictDup 6 8 8 10)
theorem t151461_ok : checkTreeNode 12 85 12 [3,1,0,5,8,0,6,11,10,7,2] [] [] t151461 = true := by
  decide +kernel
def t151460 : CertTree := (.conflictDup 4 6 8 11)
theorem t151460_ok : checkTreeNode 12 85 12 [3,1,0,5,8,11,6,0,10,7,2] [] [] t151460 = true := by
  decide +kernel
def t151459 : CertTree := (.conflictDup 1 4 8 10)
theorem t151459_ok : checkTreeNode 12 85 12 [3,1,11,5,8,0,6,0,10,7,2] [] [] t151459 = true := by
  decide +kernel
def t151458 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t151458_ok : checkTreeNode 12 85 12 [3,1,0,5,8,0,6,0,10,7,2] [11] [] t151458 = true := by
  decide +kernel
def t151457 : CertTree := (.branch false t181944 [(2,t181945),(5,t181946)])
theorem t151457_ok : checkTreeNode 12 85 12 [3,1,0,5,8,0,6,10,11,7,2] [] [] t151457 = true := by
  dsimp only [t151457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181944_ok,t181945_ok,t181946_ok]
  decide +kernel
def t151456 : CertTree := (.branch false t181941 [(2,t181942),(8,t181943)])
theorem t151456_ok : checkTreeNode 12 85 12 [3,1,0,5,8,11,6,10,0,7,2] [] [] t151456 = true := by
  dsimp only [t151456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181941_ok,t181942_ok,t181943_ok]
  decide +kernel
def t151455 : CertTree := (.conflictDup 2 4 6 8)
theorem t151455_ok : checkTreeNode 12 85 12 [3,1,11,5,8,0,6,10,0,7,2] [] [] t151455 = true := by
  decide +kernel
def t151454 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151454_ok : checkTreeNode 12 85 12 [3,1,0,5,8,0,6,10,0,7,2] [11] [] t151454 = true := by
  decide +kernel
def t151453 : CertTree := (.conflictDup 4 6 8 10)
theorem t151453_ok : checkTreeNode 12 85 12 [3,1,0,5,8,10,6,0,11,7,2] [] [] t151453 = true := by
  decide +kernel
def t151452 : CertTree := (.branch false t181938 [(2,t181939),(8,t181940)])
theorem t151452_ok : checkTreeNode 12 85 12 [3,1,0,5,8,10,6,11,0,7,2] [] [] t151452 = true := by
  dsimp only [t151452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181938_ok,t181939_ok,t181940_ok]
  decide +kernel
def t151451 : CertTree := (.conflictDup 2 4 5 7)
theorem t151451_ok : checkTreeNode 12 85 12 [3,1,11,5,8,10,6,0,0,7,2] [] [] t151451 = true := by
  decide +kernel
def t151450 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151450_ok : checkTreeNode 12 85 12 [3,1,0,5,8,10,6,0,0,7,2] [11] [] t151450 = true := by
  decide +kernel
def t151449 : CertTree := (.conflictDup 6 8 8 11)
theorem t151449_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,6,11,7,8,2] [] [] t151449 = true := by
  decide +kernel
def t151448 : CertTree := (.conflictDup 5 7 8 11)
theorem t151448_ok : checkTreeNode 12 85 12 [3,1,0,5,9,11,6,0,7,8,2] [] [] t151448 = true := by
  decide +kernel
def t151447 : CertTree := (.conflictDup 1 4 8 11)
theorem t151447_ok : checkTreeNode 12 85 12 [3,1,11,5,9,0,6,0,7,8,2] [] [] t151447 = true := by
  decide +kernel
def t151446 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t151446_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,6,0,7,8,2] [11] [] t151446 = true := by
  decide +kernel
def t151445 : CertTree := (.branch false t181935 [(2,t181936),(4,t181937)])
theorem t151445_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,6,7,11,8,2] [] [] t151445 = true := by
  dsimp only [t151445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181935_ok,t181936_ok,t181937_ok]
  decide +kernel
def t151444 : CertTree := (.branch false t181932 [(2,t181933),(8,t181934)])
theorem t151444_ok : checkTreeNode 12 85 12 [3,1,0,5,11,9,6,7,0,8,2] [] [] t151444 = true := by
  dsimp only [t151444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181932_ok,t181933_ok,t181934_ok]
  decide +kernel
def t151443 : CertTree := (.conflictDup 0 3 5 7)
theorem t151443_ok : checkTreeNode 12 85 12 [3,1,11,5,0,9,6,7,0,8,2] [] [] t151443 = true := by
  decide +kernel
def t151442 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151442_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,6,7,0,8,2] [11] [] t151442 = true := by
  decide +kernel
def t151441 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t151441_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,6,7,11,8,2] [] [] t151441 = true := by
  decide +kernel
def t151440 : CertTree := (.branch false t181929 [(2,t181930),(8,t181931)])
theorem t151440_ok : checkTreeNode 12 85 12 [3,1,0,5,9,11,6,7,0,8,2] [] [] t151440 = true := by
  dsimp only [t151440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181929_ok,t181930_ok,t181931_ok]
  decide +kernel
def t151439 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t151439_ok : checkTreeNode 12 85 12 [3,1,11,5,9,0,6,7,0,8,2] [] [] t151439 = true := by
  decide +kernel
def t151438 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151438_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,6,7,0,8,2] [11] [] t151438 = true := by
  decide +kernel
def t151437 : CertTree := (.conflictDup 6 8 8 10)
theorem t151437_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,6,11,9,8,2] [] [] t151437 = true := by
  decide +kernel
def t151436 : CertTree := (.branch false t181926 [(2,t181927),(7,t181928)])
theorem t151436_ok : checkTreeNode 12 85 12 [3,1,0,5,11,7,6,0,9,8,2] [] [] t151436 = true := by
  dsimp only [t151436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181926_ok,t181927_ok,t181928_ok]
  decide +kernel
def t151435 : CertTree := (.conflictDup 1 4 8 10)
theorem t151435_ok : checkTreeNode 12 85 12 [3,1,11,5,0,7,6,0,9,8,2] [] [] t151435 = true := by
  decide +kernel
def t151434 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t151434_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,6,0,9,8,2] [11] [] t151434 = true := by
  decide +kernel
def t151433 : CertTree := (.branch false t181923 [(2,t181924),(4,t181925)])
theorem t151433_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,6,9,11,8,2] [] [] t151433 = true := by
  dsimp only [t151433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181923_ok,t181924_ok,t181925_ok]
  decide +kernel
def t151432 : CertTree := (.branch false t181920 [(2,t181921),(8,t181922)])
theorem t151432_ok : checkTreeNode 12 85 12 [3,1,0,5,11,7,6,9,0,8,2] [] [] t151432 = true := by
  dsimp only [t151432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181920_ok,t181921_ok,t181922_ok]
  decide +kernel
def t151431 : CertTree := (.conflictDup 0 3 6 8)
theorem t151431_ok : checkTreeNode 12 85 12 [3,1,11,5,0,7,6,9,0,8,2] [] [] t151431 = true := by
  decide +kernel
def t151430 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151430_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,6,9,0,8,2] [11] [] t151430 = true := by
  decide +kernel
def t151429 : CertTree := (.conflictDup 3 6 8 11)
theorem t151429_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,6,0,11,8,2] [] [] t151429 = true := by
  decide +kernel
def t151428 : CertTree := (.branch false t181917 [(2,t181918),(8,t181919)])
theorem t151428_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,6,11,0,8,2] [] [] t151428 = true := by
  dsimp only [t151428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181917_ok,t181918_ok,t181919_ok]
  decide +kernel
def t151427 : CertTree := (.conflictDup 2 4 4 6)
theorem t151427_ok : checkTreeNode 12 85 12 [3,1,11,5,9,7,6,0,0,8,2] [] [] t151427 = true := by
  decide +kernel
def t151426 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151426_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,6,0,0,8,2] [11] [] t151426 = true := by
  decide +kernel
def t151425 : CertTree := (.dual 9996 [(833,p 0x34618830c2)] [])
theorem t151425_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,6,11,8,10,2] [] [] t151425 = true := by
  decide +kernel
def t151424 : CertTree := (.conflictDup 1 3 9 11)
theorem t151424_ok : checkTreeNode 12 85 12 [3,1,11,5,9,7,6,0,8,10,2] [] [] t151424 = true := by
  decide +kernel
def t151423 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t151423_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,6,0,8,10,2] [11] [] t151423 = true := by
  decide +kernel
def t151422 : CertTree := (.conflictDup 6 8 8 10)
theorem t151422_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,6,11,9,8,2] [] [] t151422 = true := by
  decide +kernel
def t151421 : CertTree := (.conflictDup 5 7 8 10)
theorem t151421_ok : checkTreeNode 12 85 12 [3,1,0,5,7,11,6,0,9,8,2] [] [] t151421 = true := by
  decide +kernel
def t151420 : CertTree := (.conflictDup 1 4 8 10)
theorem t151420_ok : checkTreeNode 12 85 12 [3,1,11,5,7,0,6,0,9,8,2] [] [] t151420 = true := by
  decide +kernel
def t151419 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t151419_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,6,0,9,8,2] [11] [] t151419 = true := by
  decide +kernel
def t151418 : CertTree := (.advance 3 5 t181916)
theorem t151418_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,6,9,11,8,2] [] [] t151418 = true := by
  dsimp only [t151418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181916_ok]
  decide +kernel
def t151417 : CertTree := (.advance 3 5 t181915)
theorem t151417_ok : checkTreeNode 12 85 12 [3,1,0,5,7,11,6,9,0,8,2] [] [] t151417 = true := by
  dsimp only [t151417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181915_ok]
  decide +kernel
def t151416 : CertTree := (.conflictDup 0 3 6 8)
theorem t151416_ok : checkTreeNode 12 85 12 [3,1,11,5,7,0,6,9,0,8,2] [] [] t151416 = true := by
  decide +kernel
def t151415 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151415_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,6,9,0,8,2] [11] [] t151415 = true := by
  decide +kernel
def t151414 : CertTree := (.conflictDup 3 6 8 11)
theorem t151414_ok : checkTreeNode 12 85 12 [3,1,0,5,7,9,6,0,11,8,2] [] [] t151414 = true := by
  decide +kernel
def t151413 : CertTree := (.advance 3 5 t181914)
theorem t151413_ok : checkTreeNode 12 85 12 [3,1,0,5,7,9,6,11,0,8,2] [] [] t151413 = true := by
  dsimp only [t151413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181914_ok]
  decide +kernel
def t151412 : CertTree := (.conflictDup 0 3 5 7)
theorem t151412_ok : checkTreeNode 12 85 12 [3,1,11,5,7,9,6,0,0,8,2] [] [] t151412 = true := by
  decide +kernel
def t151411 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t151411_ok : checkTreeNode 12 85 12 [3,1,0,5,7,9,6,0,0,8,2] [11] [] t151411 = true := by
  decide +kernel
def t111797 : CertTree := (.branch false t151490 [(2,t151491),(4,t151492),(5,t151493)])
theorem t111797_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,6,10,8,7,2] [] [] t111797 = true := by
  dsimp only [t111797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151490_ok,t151491_ok,t151492_ok,t151493_ok]
  decide +kernel
def t111796 : CertTree := (.branch false t151486 [(2,t151487),(4,t151488),(7,t151489)])
theorem t111796_ok : checkTreeNode 12 85 11 [3,1,0,5,0,10,6,0,8,7,2] [] [] t111796 = true := by
  dsimp only [t111796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151486_ok,t151487_ok,t151488_ok,t151489_ok]
  decide +kernel
def t111795 : CertTree := (.conflictDup 3 5 8 10)
theorem t111795_ok : checkTreeNode 12 85 11 [3,1,0,5,10,0,6,0,8,7,2] [] [] t111795 = true := by
  decide +kernel
def t111794 : CertTree := (.conflictDup 2 4 8 10)
theorem t111794_ok : checkTreeNode 12 85 11 [3,1,10,5,0,0,6,0,8,7,2] [] [] t111794 = true := by
  decide +kernel
def t111793 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t111793_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,6,0,8,7,2] [10] [] t111793 = true := by
  decide +kernel
def t111792 : CertTree := (.branch false t151482 [(2,t151483),(4,t151484),(5,t151485)])
theorem t111792_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,6,8,10,7,2] [] [] t111792 = true := by
  dsimp only [t111792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151482_ok,t151483_ok,t151484_ok,t151485_ok]
  decide +kernel
def t111791 : CertTree := (.branch false t151478 [(2,t151479),(4,t151480),(8,t151481)])
theorem t111791_ok : checkTreeNode 12 85 11 [3,1,0,5,0,10,6,8,0,7,2] [] [] t111791 = true := by
  dsimp only [t111791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151478_ok,t151479_ok,t151480_ok,t151481_ok]
  decide +kernel
def t111790 : CertTree := (.branch false t151474 [(2,t151475),(5,t151476),(8,t151477)])
theorem t111790_ok : checkTreeNode 12 85 11 [3,1,0,5,10,0,6,8,0,7,2] [] [] t111790 = true := by
  dsimp only [t111790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151474_ok,t151475_ok,t151476_ok,t151477_ok]
  decide +kernel
def t111789 : CertTree := (.conflictDup 0 3 6 8)
theorem t111789_ok : checkTreeNode 12 85 11 [3,1,10,5,0,0,6,8,0,7,2] [] [] t111789 = true := by
  decide +kernel
def t111788 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111788_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,6,8,0,7,2] [10] [] t111788 = true := by
  decide +kernel
def t111787 : CertTree := (.branch false t151470 [(2,t151471),(4,t151472),(7,t151473)])
theorem t111787_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,6,0,10,7,2] [] [] t111787 = true := by
  dsimp only [t111787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151470_ok,t151471_ok,t151472_ok,t151473_ok]
  decide +kernel
def t111786 : CertTree := (.branch false t151466 [(2,t151467),(4,t151468),(8,t151469)])
theorem t111786_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,6,10,0,7,2] [] [] t111786 = true := by
  dsimp only [t111786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151466_ok,t151467_ok,t151468_ok,t151469_ok]
  decide +kernel
def t111785 : CertTree := (.branch false t151462 [(2,t151463),(7,t151464),(8,t151465)])
theorem t111785_ok : checkTreeNode 12 85 11 [3,1,0,5,10,8,6,0,0,7,2] [] [] t111785 = true := by
  dsimp only [t111785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151462_ok,t151463_ok,t151464_ok,t151465_ok]
  decide +kernel
def t111784 : CertTree := (.conflictDup 0 3 5 7)
theorem t111784_ok : checkTreeNode 12 85 11 [3,1,10,5,0,8,6,0,0,7,2] [] [] t111784 = true := by
  decide +kernel
def t111783 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111783_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,6,0,0,7,2] [10] [] t111783 = true := by
  decide +kernel
def t111782 : CertTree := (.branch false t151458 [(2,t151459),(5,t151460),(7,t151461)])
theorem t111782_ok : checkTreeNode 12 85 11 [3,1,0,5,8,0,6,0,10,7,2] [] [] t111782 = true := by
  dsimp only [t111782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151458_ok,t151459_ok,t151460_ok,t151461_ok]
  decide +kernel
def t111781 : CertTree := (.branch false t151454 [(2,t151455),(5,t151456),(8,t151457)])
theorem t111781_ok : checkTreeNode 12 85 11 [3,1,0,5,8,0,6,10,0,7,2] [] [] t111781 = true := by
  dsimp only [t111781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151454_ok,t151455_ok,t151456_ok,t151457_ok]
  decide +kernel
def t111780 : CertTree := (.branch false t151450 [(2,t151451),(7,t151452),(8,t151453)])
theorem t111780_ok : checkTreeNode 12 85 11 [3,1,0,5,8,10,6,0,0,7,2] [] [] t111780 = true := by
  dsimp only [t111780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151450_ok,t151451_ok,t151452_ok,t151453_ok]
  decide +kernel
def t111779 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t111779_ok : checkTreeNode 12 85 11 [3,1,10,5,8,0,6,0,0,7,2] [] [] t111779 = true := by
  decide +kernel
def t111778 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111778_ok : checkTreeNode 12 85 11 [3,1,0,5,8,0,6,0,0,7,2] [10] [] t111778 = true := by
  decide +kernel
def t111777 : CertTree := (.branch false t151446 [(2,t151447),(5,t151448),(7,t151449)])
theorem t111777_ok : checkTreeNode 12 85 11 [3,1,0,5,9,0,6,0,7,8,2] [] [] t111777 = true := by
  dsimp only [t111777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151446_ok,t151447_ok,t151448_ok,t151449_ok]
  decide +kernel
def t111776 : CertTree := (.conflictDup 6 8 8 10)
theorem t111776_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,6,10,7,9,2] [] [] t111776 = true := by
  decide +kernel
def t111775 : CertTree := (.conflictDup 4 6 8 11)
theorem t111775_ok : checkTreeNode 12 85 11 [3,1,0,5,10,8,6,0,7,9,2] [] [] t111775 = true := by
  decide +kernel
def t111774 : CertTree := (.conflictDup 1 3 9 11)
theorem t111774_ok : checkTreeNode 12 85 11 [3,1,10,5,0,8,6,0,7,9,2] [] [] t111774 = true := by
  decide +kernel
def t111773 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111773_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,6,0,7,9,2] [10] [] t111773 = true := by
  decide +kernel
def t111772 : CertTree := (.conflictDup 6 8 8 10)
theorem t111772_ok : checkTreeNode 12 85 11 [3,1,0,5,8,0,6,10,7,9,2] [] [] t111772 = true := by
  decide +kernel
def t111771 : CertTree := (.conflictDup 4 6 8 11)
theorem t111771_ok : checkTreeNode 12 85 11 [3,1,0,5,8,10,6,0,7,9,2] [] [] t111771 = true := by
  decide +kernel
def t111770 : CertTree := (.conflictDup 1 3 9 11)
theorem t111770_ok : checkTreeNode 12 85 11 [3,1,10,5,8,0,6,0,7,9,2] [] [] t111770 = true := by
  decide +kernel
def t111769 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111769_ok : checkTreeNode 12 85 11 [3,1,0,5,8,0,6,0,7,9,2] [10] [] t111769 = true := by
  decide +kernel
def t111768 : CertTree := (.conflictDup 4 6 8 10)
theorem t111768_ok : checkTreeNode 12 85 11 [3,1,0,5,8,9,6,0,7,10,2] [] [] t111768 = true := by
  decide +kernel
def t111767 : CertTree := (.conflictDup 4 6 7 9)
theorem t111767_ok : checkTreeNode 12 85 11 [3,1,0,5,8,9,6,10,7,0,2] [] [] t111767 = true := by
  decide +kernel
def t111766 : CertTree := (.conflictDup 2 4 5 7)
theorem t111766_ok : checkTreeNode 12 85 11 [3,1,10,5,8,9,6,0,7,0,2] [] [] t111766 = true := by
  decide +kernel
def t111765 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111765_ok : checkTreeNode 12 85 11 [3,1,0,5,8,9,6,0,7,0,2] [10] [] t111765 = true := by
  decide +kernel
def t111764 : CertTree := (.branch false t151442 [(2,t151443),(4,t151444),(8,t151445)])
theorem t111764_ok : checkTreeNode 12 85 11 [3,1,0,5,0,9,6,7,0,8,2] [] [] t111764 = true := by
  dsimp only [t111764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151442_ok,t151443_ok,t151444_ok,t151445_ok]
  decide +kernel
def t111763 : CertTree := (.branch false t151438 [(2,t151439),(5,t151440),(8,t151441)])
theorem t111763_ok : checkTreeNode 12 85 11 [3,1,0,5,9,0,6,7,0,8,2] [] [] t111763 = true := by
  dsimp only [t111763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151438_ok,t151439_ok,t151440_ok,t151441_ok]
  decide +kernel
def t111762 : CertTree := (.conflictDup 5 8 8 11)
theorem t111762_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,6,7,10,9,2] [] [] t111762 = true := by
  decide +kernel
def t111761 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t111761_ok : checkTreeNode 12 85 11 [3,1,0,5,10,8,6,7,0,9,2] [] [] t111761 = true := by
  decide +kernel
def t111760 : CertTree := (.conflictDup 1 3 9 11)
theorem t111760_ok : checkTreeNode 12 85 11 [3,1,10,5,0,8,6,7,0,9,2] [] [] t111760 = true := by
  decide +kernel
def t111759 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t111759_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,6,7,0,9,2] [10] [] t111759 = true := by
  decide +kernel
def t111758 : CertTree := (.branch false t151434 [(2,t151435),(4,t151436),(7,t151437)])
theorem t111758_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,6,0,9,8,2] [] [] t111758 = true := by
  dsimp only [t111758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151434_ok,t151435_ok,t151436_ok,t151437_ok]
  decide +kernel
def t111757 : CertTree := (.branch false t151430 [(2,t151431),(4,t151432),(8,t151433)])
theorem t111757_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,6,9,0,8,2] [] [] t111757 = true := by
  dsimp only [t111757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151430_ok,t151431_ok,t151432_ok,t151433_ok]
  decide +kernel
def t111756 : CertTree := (.branch false t151426 [(2,t151427),(7,t151428),(8,t151429)])
theorem t111756_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,6,0,0,8,2] [] [] t111756 = true := by
  dsimp only [t111756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151426_ok,t151427_ok,t151428_ok,t151429_ok]
  decide +kernel
def t111755 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t111755_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,6,10,8,9,2] [] [] t111755 = true := by
  decide +kernel
def t111754 : CertTree := (.conflictDup 4 6 8 10)
theorem t111754_ok : checkTreeNode 12 85 11 [3,1,0,5,10,7,6,0,8,9,2] [] [] t111754 = true := by
  decide +kernel
def t111753 : CertTree := (.conflictDup 1 3 9 11)
theorem t111753_ok : checkTreeNode 12 85 11 [3,1,10,5,0,7,6,0,8,9,2] [] [] t111753 = true := by
  decide +kernel
def t111752 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111752_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,6,0,8,9,2] [10] [] t111752 = true := by
  decide +kernel
def t111751 : CertTree := (.branch false t151423 [(2,t151424),(7,t151425)])
theorem t111751_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,6,0,8,10,2] [] [] t111751 = true := by
  dsimp only [t111751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151423_ok,t151424_ok,t151425_ok]
  decide +kernel
def t111750 : CertTree := (.conflictDup 4 6 6 8)
theorem t111750_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,6,10,8,0,2] [] [] t111750 = true := by
  decide +kernel
def t111749 : CertTree := (.conflictDup 1 4 4 6)
theorem t111749_ok : checkTreeNode 12 85 11 [3,1,10,5,9,7,6,0,8,0,2] [] [] t111749 = true := by
  decide +kernel
def t111748 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111748_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,6,0,8,0,2] [10] [] t111748 = true := by
  decide +kernel
def t111747 : CertTree := (.conflictDup 5 8 8 11)
theorem t111747_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,6,8,10,9,2] [] [] t111747 = true := by
  decide +kernel
def t111746 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t111746_ok : checkTreeNode 12 85 11 [3,1,0,5,10,7,6,8,0,9,2] [] [] t111746 = true := by
  decide +kernel
def t111745 : CertTree := (.conflictDup 1 3 9 11)
theorem t111745_ok : checkTreeNode 12 85 11 [3,1,10,5,0,7,6,8,0,9,2] [] [] t111745 = true := by
  decide +kernel
def t111744 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t111744_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,6,8,0,9,2] [10] [] t111744 = true := by
  decide +kernel
def t111743 : CertTree := (.branch false t151419 [(2,t151420),(5,t151421),(7,t151422)])
theorem t111743_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,6,0,9,8,2] [] [] t111743 = true := by
  dsimp only [t111743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151419_ok,t151420_ok,t151421_ok,t151422_ok]
  decide +kernel
def t111742 : CertTree := (.branch false t151415 [(2,t151416),(5,t151417),(8,t151418)])
theorem t111742_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,6,9,0,8,2] [] [] t111742 = true := by
  dsimp only [t111742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151415_ok,t151416_ok,t151417_ok,t151418_ok]
  decide +kernel
def t111741 : CertTree := (.branch false t151411 [(2,t151412),(7,t151413),(8,t151414)])
theorem t111741_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,6,0,0,8,2] [] [] t111741 = true := by
  dsimp only [t111741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151411_ok,t151412_ok,t151413_ok,t151414_ok]
  decide +kernel
def t111740 : CertTree := (.dual 9999 [(556,p 0x4c831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t111740_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,6,10,8,9,2] [] [] t111740 = true := by
  decide +kernel
def t111739 : CertTree := (.conflictDup 4 6 8 10)
theorem t111739_ok : checkTreeNode 12 85 11 [3,1,0,5,7,10,6,0,8,9,2] [] [] t111739 = true := by
  decide +kernel
def t111738 : CertTree := (.conflictDup 1 3 9 11)
theorem t111738_ok : checkTreeNode 12 85 11 [3,1,10,5,7,0,6,0,8,9,2] [] [] t111738 = true := by
  decide +kernel
def t111737 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111737_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,6,0,8,9,2] [10] [] t111737 = true := by
  decide +kernel
def t111736 : CertTree := (.conflictDup 3 5 9 11)
theorem t111736_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,6,0,8,10,2] [] [] t111736 = true := by
  decide +kernel
def t111735 : CertTree := (.conflictDup 4 6 6 8)
theorem t111735_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,6,10,8,0,2] [] [] t111735 = true := by
  decide +kernel
def t111734 : CertTree := (.conflictDup 2 4 5 7)
theorem t111734_ok : checkTreeNode 12 85 11 [3,1,10,5,7,9,6,0,8,0,2] [] [] t111734 = true := by
  decide +kernel
def t111733 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111733_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,6,0,8,0,2] [10] [] t111733 = true := by
  decide +kernel
def t111732 : CertTree := (.conflictDup 4 7 8 11)
theorem t111732_ok : checkTreeNode 12 85 11 [3,1,0,5,7,8,6,0,10,9,2] [] [] t111732 = true := by
  decide +kernel
def t111731 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t111731_ok : checkTreeNode 12 85 11 [3,1,0,5,7,8,6,10,0,9,2] [] [] t111731 = true := by
  decide +kernel
def t111730 : CertTree := (.conflictDup 1 3 9 11)
theorem t111730_ok : checkTreeNode 12 85 11 [3,1,10,5,7,8,6,0,0,9,2] [] [] t111730 = true := by
  decide +kernel
def t111729 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t111729_ok : checkTreeNode 12 85 11 [3,1,0,5,7,8,6,0,0,9,2] [10] [] t111729 = true := by
  decide +kernel
def t111728 : CertTree := (.conflictDup 3 5 9 11)
theorem t111728_ok : checkTreeNode 12 85 11 [3,1,0,5,7,8,6,0,9,10,2] [] [] t111728 = true := by
  decide +kernel
def t111727 : CertTree := (.dual 9998 [(769,p 0xb96a48b5205a8e34618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t111727_ok : checkTreeNode 12 85 11 [3,1,0,5,7,8,6,10,9,0,2] [] [] t111727 = true := by
  decide +kernel
def t111726 : CertTree := (.conflictDup 0 3 5 7)
theorem t111726_ok : checkTreeNode 12 85 11 [3,1,10,5,7,8,6,0,9,0,2] [] [] t111726 = true := by
  decide +kernel
def t111725 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t111725_ok : checkTreeNode 12 85 11 [3,1,0,5,7,8,6,0,9,0,2] [10] [] t111725 = true := by
  decide +kernel
def t73357 : CertTree := (.branch false t111793 [(2,t111794),(4,t111795),(5,t111796),(7,t111797)])
theorem t73357_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,6,0,8,7,2] [] [] t73357 = true := by
  dsimp only [t73357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111793_ok,t111794_ok,t111795_ok,t111796_ok,t111797_ok]
  decide +kernel
def t73356 : CertTree := (.branch false t111788 [(2,t111789),(4,t111790),(5,t111791),(8,t111792)])
theorem t73356_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,6,8,0,7,2] [] [] t73356 = true := by
  dsimp only [t73356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111788_ok,t111789_ok,t111790_ok,t111791_ok,t111792_ok]
  decide +kernel
def t73355 : CertTree := (.branch false t111783 [(2,t111784),(4,t111785),(7,t111786),(8,t111787)])
theorem t73355_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,6,0,0,7,2] [] [] t73355 = true := by
  dsimp only [t73355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111783_ok,t111784_ok,t111785_ok,t111786_ok,t111787_ok]
  decide +kernel
def t73354 : CertTree := (.branch false t111778 [(2,t111779),(5,t111780),(7,t111781),(8,t111782)])
theorem t73354_ok : checkTreeNode 12 85 10 [3,1,0,5,8,0,6,0,0,7,2] [] [] t73354 = true := by
  dsimp only [t73354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111778_ok,t111779_ok,t111780_ok,t111781_ok,t111782_ok]
  decide +kernel
def t73353 : CertTree := (.conflictDup 6 8 8 10)
theorem t73353_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,6,9,7,8,2] [] [] t73353 = true := by
  decide +kernel
def t73352 : CertTree := (.conflictDup 5 7 8 10)
theorem t73352_ok : checkTreeNode 12 85 10 [3,1,0,5,0,9,6,0,7,8,2] [] [] t73352 = true := by
  decide +kernel
def t73351 : CertTree := (.advance 9 11 t111777)
theorem t73351_ok : checkTreeNode 12 85 10 [3,1,0,5,9,0,6,0,7,8,2] [] [] t73351 = true := by
  dsimp only [t73351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111777_ok]
  decide +kernel
def t73350 : CertTree := (.conflictDup 1 3 9 11)
theorem t73350_ok : checkTreeNode 12 85 10 [3,1,9,5,0,0,6,0,7,8,2] [] [] t73350 = true := by
  decide +kernel
def t73349 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t73349_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,6,0,7,8,2] [9] [] t73349 = true := by
  decide +kernel
def t73348 : CertTree := (.branch false t111773 [(2,t111774),(4,t111775),(7,t111776)])
theorem t73348_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,6,0,7,9,2] [] [] t73348 = true := by
  dsimp only [t73348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111773_ok,t111774_ok,t111775_ok,t111776_ok]
  decide +kernel
def t73347 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73347_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,6,9,7,0,2] [] [] t73347 = true := by
  decide +kernel
def t73346 : CertTree := (.conflictDup 3 5 5 7)
theorem t73346_ok : checkTreeNode 12 85 10 [3,1,0,5,9,8,6,0,7,0,2] [] [] t73346 = true := by
  decide +kernel
def t73345 : CertTree := (.conflictDup 2 4 5 7)
theorem t73345_ok : checkTreeNode 12 85 10 [3,1,9,5,0,8,6,0,7,0,2] [] [] t73345 = true := by
  decide +kernel
def t73344 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t73344_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,6,0,7,0,2] [9] [] t73344 = true := by
  decide +kernel
def t73343 : CertTree := (.branch false t111769 [(2,t111770),(5,t111771),(7,t111772)])
theorem t73343_ok : checkTreeNode 12 85 10 [3,1,0,5,8,0,6,0,7,9,2] [] [] t73343 = true := by
  dsimp only [t73343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111769_ok,t111770_ok,t111771_ok,t111772_ok]
  decide +kernel
def t73342 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t73342_ok : checkTreeNode 12 85 10 [3,1,0,5,8,0,6,9,7,0,2] [] [] t73342 = true := by
  decide +kernel
def t73341 : CertTree := (.branch false t111765 [(2,t111766),(7,t111767),(9,t111768)])
theorem t73341_ok : checkTreeNode 12 85 10 [3,1,0,5,8,9,6,0,7,0,2] [] [] t73341 = true := by
  dsimp only [t73341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111765_ok,t111766_ok,t111767_ok,t111768_ok]
  decide +kernel
def t73340 : CertTree := (.conflictDup 0 3 3 5)
theorem t73340_ok : checkTreeNode 12 85 10 [3,1,9,5,8,0,6,0,7,0,2] [] [] t73340 = true := by
  decide +kernel
def t73339 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t73339_ok : checkTreeNode 12 85 10 [3,1,0,5,8,0,6,0,7,0,2] [9] [] t73339 = true := by
  decide +kernel
def t73338 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t73338_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,6,7,9,8,2] [] [] t73338 = true := by
  decide +kernel
def t73337 : CertTree := (.advance 9 11 t111764)
theorem t73337_ok : checkTreeNode 12 85 10 [3,1,0,5,0,9,6,7,0,8,2] [] [] t73337 = true := by
  dsimp only [t73337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111764_ok]
  decide +kernel
def t73336 : CertTree := (.advance 9 11 t111763)
theorem t73336_ok : checkTreeNode 12 85 10 [3,1,0,5,9,0,6,7,0,8,2] [] [] t73336 = true := by
  dsimp only [t73336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111763_ok]
  decide +kernel
def t73335 : CertTree := (.conflictDup 1 3 9 11)
theorem t73335_ok : checkTreeNode 12 85 10 [3,1,9,5,0,0,6,7,0,8,2] [] [] t73335 = true := by
  decide +kernel
def t73334 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73334_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,6,7,0,8,2] [9] [] t73334 = true := by
  decide +kernel
def t73333 : CertTree := (.branch false t111759 [(2,t111760),(4,t111761),(8,t111762)])
theorem t73333_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,6,7,0,9,2] [] [] t73333 = true := by
  dsimp only [t73333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111759_ok,t111760_ok,t111761_ok,t111762_ok]
  decide +kernel
def t73332 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73332_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,6,7,9,0,2] [] [] t73332 = true := by
  decide +kernel
def t73331 : CertTree := (.conflictDup 3 5 5 7)
theorem t73331_ok : checkTreeNode 12 85 10 [3,1,0,5,9,8,6,7,0,0,2] [] [] t73331 = true := by
  decide +kernel
def t73330 : CertTree := (.conflictDup 0 3 6 8)
theorem t73330_ok : checkTreeNode 12 85 10 [3,1,9,5,0,8,6,7,0,0,2] [] [] t73330 = true := by
  decide +kernel
def t73329 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t73329_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,6,7,0,0,2] [9] [] t73329 = true := by
  decide +kernel
def t73328 : CertTree := (.advance 9 11 t111758)
theorem t73328_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,6,0,9,8,2] [] [] t73328 = true := by
  dsimp only [t73328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111758_ok]
  decide +kernel
def t73327 : CertTree := (.advance 9 11 t111757)
theorem t73327_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,6,9,0,8,2] [] [] t73327 = true := by
  dsimp only [t73327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111757_ok]
  decide +kernel
def t73326 : CertTree := (.advance 9 11 t111756)
theorem t73326_ok : checkTreeNode 12 85 10 [3,1,0,5,9,7,6,0,0,8,2] [] [] t73326 = true := by
  dsimp only [t73326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111756_ok]
  decide +kernel
def t73325 : CertTree := (.conflictDup 1 3 9 11)
theorem t73325_ok : checkTreeNode 12 85 10 [3,1,9,5,0,7,6,0,0,8,2] [] [] t73325 = true := by
  decide +kernel
def t73324 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t73324_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,6,0,0,8,2] [9] [] t73324 = true := by
  decide +kernel
def t73323 : CertTree := (.branch false t111752 [(2,t111753),(4,t111754),(7,t111755)])
theorem t73323_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,6,0,8,9,2] [] [] t73323 = true := by
  dsimp only [t73323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111752_ok,t111753_ok,t111754_ok,t111755_ok]
  decide +kernel
def t73322 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73322_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,6,9,8,0,2] [] [] t73322 = true := by
  decide +kernel
def t73321 : CertTree := (.branch false t111748 [(2,t111749),(7,t111750),(9,t111751)])
theorem t73321_ok : checkTreeNode 12 85 10 [3,1,0,5,9,7,6,0,8,0,2] [] [] t73321 = true := by
  dsimp only [t73321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111748_ok,t111749_ok,t111750_ok,t111751_ok]
  decide +kernel
def t73320 : CertTree := (.conflictDup 0 3 5 7)
theorem t73320_ok : checkTreeNode 12 85 10 [3,1,9,5,0,7,6,0,8,0,2] [] [] t73320 = true := by
  decide +kernel
def t73319 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t73319_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,6,0,8,0,2] [9] [] t73319 = true := by
  decide +kernel
def t73318 : CertTree := (.branch false t111744 [(2,t111745),(4,t111746),(8,t111747)])
theorem t73318_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,6,8,0,9,2] [] [] t73318 = true := by
  dsimp only [t73318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111744_ok,t111745_ok,t111746_ok,t111747_ok]
  decide +kernel
def t73317 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73317_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,6,8,9,0,2] [] [] t73317 = true := by
  decide +kernel
def t73316 : CertTree := (.conflictDup 3 5 6 8)
theorem t73316_ok : checkTreeNode 12 85 10 [3,1,0,5,9,7,6,8,0,0,2] [] [] t73316 = true := by
  decide +kernel
def t73315 : CertTree := (.conflictDup 2 4 6 8)
theorem t73315_ok : checkTreeNode 12 85 10 [3,1,9,5,0,7,6,8,0,0,2] [] [] t73315 = true := by
  decide +kernel
def t73314 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t73314_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,6,8,0,0,2] [9] [] t73314 = true := by
  decide +kernel
def t73313 : CertTree := (.advance 9 11 t111743)
theorem t73313_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,6,0,9,8,2] [] [] t73313 = true := by
  dsimp only [t73313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111743_ok]
  decide +kernel
def t73312 : CertTree := (.advance 9 11 t111742)
theorem t73312_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,6,9,0,8,2] [] [] t73312 = true := by
  dsimp only [t73312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111742_ok]
  decide +kernel
def t73311 : CertTree := (.advance 9 11 t111741)
theorem t73311_ok : checkTreeNode 12 85 10 [3,1,0,5,7,9,6,0,0,8,2] [] [] t73311 = true := by
  dsimp only [t73311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111741_ok]
  decide +kernel
def t73310 : CertTree := (.conflictDup 1 3 9 11)
theorem t73310_ok : checkTreeNode 12 85 10 [3,1,9,5,7,0,6,0,0,8,2] [] [] t73310 = true := by
  decide +kernel
def t73309 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t73309_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,6,0,0,8,2] [9] [] t73309 = true := by
  decide +kernel
def t73308 : CertTree := (.branch false t111737 [(2,t111738),(5,t111739),(7,t111740)])
theorem t73308_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,6,0,8,9,2] [] [] t73308 = true := by
  dsimp only [t73308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111737_ok,t111738_ok,t111739_ok,t111740_ok]
  decide +kernel
def t73307 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t73307_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,6,9,8,0,2] [] [] t73307 = true := by
  decide +kernel
def t73306 : CertTree := (.branch false t111733 [(2,t111734),(7,t111735),(9,t111736)])
theorem t73306_ok : checkTreeNode 12 85 10 [3,1,0,5,7,9,6,0,8,0,2] [] [] t73306 = true := by
  dsimp only [t73306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111733_ok,t111734_ok,t111735_ok,t111736_ok]
  decide +kernel
def t73305 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t73305_ok : checkTreeNode 12 85 10 [3,1,9,5,7,0,6,0,8,0,2] [] [] t73305 = true := by
  decide +kernel
def t73304 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t73304_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,6,0,8,0,2] [9] [] t73304 = true := by
  decide +kernel
def t73303 : CertTree := (.branch false t111729 [(2,t111730),(7,t111731),(8,t111732)])
theorem t73303_ok : checkTreeNode 12 85 10 [3,1,0,5,7,8,6,0,0,9,2] [] [] t73303 = true := by
  dsimp only [t73303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111729_ok,t111730_ok,t111731_ok,t111732_ok]
  decide +kernel
def t73302 : CertTree := (.branch false t111725 [(2,t111726),(7,t111727),(9,t111728)])
theorem t73302_ok : checkTreeNode 12 85 10 [3,1,0,5,7,8,6,0,9,0,2] [] [] t73302 = true := by
  dsimp only [t73302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111725_ok,t111726_ok,t111727_ok,t111728_ok]
  decide +kernel
def t73301 : CertTree := (.conflictDup 4 6 6 8)
theorem t73301_ok : checkTreeNode 12 85 10 [3,1,0,5,7,8,6,9,0,0,2] [] [] t73301 = true := by
  decide +kernel
def t73300 : CertTree := (.conflictDup 2 4 5 7)
theorem t73300_ok : checkTreeNode 12 85 10 [3,1,9,5,7,8,6,0,0,0,2] [] [] t73300 = true := by
  decide +kernel
def t73299 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t73299_ok : checkTreeNode 12 85 10 [3,1,0,5,7,8,6,0,0,0,2] [9] [] t73299 = true := by
  decide +kernel
def t39584 : CertTree := (.advance 9 11 t73357)
theorem t39584_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,6,0,8,7,2] [] [] t39584 = true := by
  dsimp only [t39584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73357_ok]
  decide +kernel
def t39583 : CertTree := (.advance 9 11 t73356)
theorem t39583_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,6,8,0,7,2] [] [] t39583 = true := by
  dsimp only [t39583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73356_ok]
  decide +kernel
def t39582 : CertTree := (.advance 9 11 t73355)
theorem t39582_ok : checkTreeNode 12 85 9 [3,1,0,5,0,8,6,0,0,7,2] [] [] t39582 = true := by
  dsimp only [t39582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73355_ok]
  decide +kernel
def t39581 : CertTree := (.advance 9 11 t73354)
theorem t39581_ok : checkTreeNode 12 85 9 [3,1,0,5,8,0,6,0,0,7,2] [] [] t39581 = true := by
  dsimp only [t39581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73354_ok]
  decide +kernel
def t39580 : CertTree := (.conflictDup 1 3 9 11)
theorem t39580_ok : checkTreeNode 12 85 9 [3,1,8,5,0,0,6,0,0,7,2] [] [] t39580 = true := by
  decide +kernel
def t39579 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t39579_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,6,0,0,7,2] [8] [] t39579 = true := by
  decide +kernel
def t39578 : CertTree := (.branch false t73349 [(2,t73350),(4,t73351),(5,t73352),(7,t73353)])
theorem t39578_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,6,0,7,8,2] [] [] t39578 = true := by
  dsimp only [t39578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73349_ok,t73350_ok,t73351_ok,t73352_ok,t73353_ok]
  decide +kernel
def t39577 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t39577_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,6,8,7,0,2] [] [] t39577 = true := by
  decide +kernel
def t39576 : CertTree := (.branch false t73344 [(2,t73345),(4,t73346),(7,t73347),(9,t73348)])
theorem t39576_ok : checkTreeNode 12 85 9 [3,1,0,5,0,8,6,0,7,0,2] [] [] t39576 = true := by
  dsimp only [t39576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73344_ok,t73345_ok,t73346_ok,t73347_ok,t73348_ok]
  decide +kernel
def t39575 : CertTree := (.branch false t73339 [(2,t73340),(5,t73341),(7,t73342),(9,t73343)])
theorem t39575_ok : checkTreeNode 12 85 9 [3,1,0,5,8,0,6,0,7,0,2] [] [] t39575 = true := by
  dsimp only [t39575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73339_ok,t73340_ok,t73341_ok,t73342_ok,t73343_ok]
  decide +kernel
def t39574 : CertTree := (.dual 10000 [(64,p 0x172d492e4a0e44f18a40c51852882942),(1019,p 0x5cb524b9283913c62902946),(63,p 0x5cb52499283913c62902946),(128,p 0x2e5a924c841c89e2948),(382,p 0x2e5a9244841c79a2948),(382,p 0x5a9421081a314a),(64,p 0x529421081a314a),(382,p 0x529421081a294a)] [])
theorem t39574_ok : checkTreeNode 12 85 9 [3,1,8,5,0,0,6,0,7,0,2] [] [] t39574 = true := by
  decide +kernel
def t39573 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t39573_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,6,0,7,0,2] [8] [] t39573 = true := by
  decide +kernel
def t39572 : CertTree := (.branch false t73334 [(2,t73335),(4,t73336),(5,t73337),(8,t73338)])
theorem t39572_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,6,7,0,8,2] [] [] t39572 = true := by
  dsimp only [t39572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73334_ok,t73335_ok,t73336_ok,t73337_ok,t73338_ok]
  decide +kernel
def t39571 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t39571_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,6,7,8,0,2] [] [] t39571 = true := by
  decide +kernel
def t39570 : CertTree := (.branch false t73329 [(2,t73330),(4,t73331),(8,t73332),(9,t73333)])
theorem t39570_ok : checkTreeNode 12 85 9 [3,1,0,5,0,8,6,7,0,0,2] [] [] t39570 = true := by
  dsimp only [t39570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73329_ok,t73330_ok,t73331_ok,t73332_ok,t73333_ok]
  decide +kernel
def t39569 : CertTree := (.conflictDup 3 5 6 8)
theorem t39569_ok : checkTreeNode 12 85 9 [3,1,0,5,8,0,6,7,0,0,2] [] [] t39569 = true := by
  decide +kernel
def t39568 : CertTree := (.conflictDup 2 4 6 8)
theorem t39568_ok : checkTreeNode 12 85 9 [3,1,8,5,0,0,6,7,0,0,2] [] [] t39568 = true := by
  decide +kernel
def t39567 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t39567_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,6,7,0,0,2] [8] [] t39567 = true := by
  decide +kernel
def t39566 : CertTree := (.branch false t73324 [(2,t73325),(4,t73326),(7,t73327),(8,t73328)])
theorem t39566_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,6,0,0,8,2] [] [] t39566 = true := by
  dsimp only [t39566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73324_ok,t73325_ok,t73326_ok,t73327_ok,t73328_ok]
  decide +kernel
def t39565 : CertTree := (.branch false t73319 [(2,t73320),(4,t73321),(7,t73322),(9,t73323)])
theorem t39565_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,6,0,8,0,2] [] [] t39565 = true := by
  dsimp only [t39565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73319_ok,t73320_ok,t73321_ok,t73322_ok,t73323_ok]
  decide +kernel
def t39564 : CertTree := (.branch false t73314 [(2,t73315),(4,t73316),(8,t73317),(9,t73318)])
theorem t39564_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,6,8,0,0,2] [] [] t39564 = true := by
  dsimp only [t39564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73314_ok,t73315_ok,t73316_ok,t73317_ok,t73318_ok]
  decide +kernel
def t39563 : CertTree := (.conflictDup 3 5 5 7)
theorem t39563_ok : checkTreeNode 12 85 9 [3,1,0,5,8,7,6,0,0,0,2] [] [] t39563 = true := by
  decide +kernel
def t39562 : CertTree := (.conflictDup 2 4 5 7)
theorem t39562_ok : checkTreeNode 12 85 9 [3,1,8,5,0,7,6,0,0,0,2] [] [] t39562 = true := by
  decide +kernel
def t39561 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t39561_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,6,0,0,0,2] [8] [] t39561 = true := by
  decide +kernel
def t39560 : CertTree := (.branch false t73309 [(2,t73310),(5,t73311),(7,t73312),(8,t73313)])
theorem t39560_ok : checkTreeNode 12 85 9 [3,1,0,5,7,0,6,0,0,8,2] [] [] t39560 = true := by
  dsimp only [t39560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73309_ok,t73310_ok,t73311_ok,t73312_ok,t73313_ok]
  decide +kernel
def t39559 : CertTree := (.branch false t73304 [(2,t73305),(5,t73306),(7,t73307),(9,t73308)])
theorem t39559_ok : checkTreeNode 12 85 9 [3,1,0,5,7,0,6,0,8,0,2] [] [] t39559 = true := by
  dsimp only [t39559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73304_ok,t73305_ok,t73306_ok,t73307_ok,t73308_ok]
  decide +kernel
def t39558 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t39558_ok : checkTreeNode 12 85 9 [3,1,0,5,7,0,6,8,0,0,2] [] [] t39558 = true := by
  decide +kernel
def t39557 : CertTree := (.branch false t73299 [(2,t73300),(7,t73301),(8,t73302),(9,t73303)])
theorem t39557_ok : checkTreeNode 12 85 9 [3,1,0,5,7,8,6,0,0,0,2] [] [] t39557 = true := by
  dsimp only [t39557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73299_ok,t73300_ok,t73301_ok,t73302_ok,t73303_ok]
  decide +kernel
def t39556 : CertTree := (.conflictDup 0 3 3 5)
theorem t39556_ok : checkTreeNode 12 85 9 [3,1,8,5,7,0,6,0,0,0,2] [] [] t39556 = true := by
  decide +kernel
def t39555 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t39555_ok : checkTreeNode 12 85 9 [3,1,0,5,7,0,6,0,0,0,2] [8] [] t39555 = true := by
  decide +kernel
def t19629 : CertTree := (.branch false t39579 [(2,t39580),(4,t39581),(5,t39582),(7,t39583),(8,t39584)])
theorem t19629_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,6,0,0,7,2] [] [] t19629 = true := by
  dsimp only [t19629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39579_ok,t39580_ok,t39581_ok,t39582_ok,t39583_ok,t39584_ok]
  decide +kernel
def t19628 : CertTree := (.branch false t39573 [(2,t39574),(4,t39575),(5,t39576),(7,t39577),(9,t39578)])
theorem t19628_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,6,0,7,0,2] [] [] t19628 = true := by
  dsimp only [t19628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39573_ok,t39574_ok,t39575_ok,t39576_ok,t39577_ok,t39578_ok]
  decide +kernel
def t19627 : CertTree := (.branch false t39567 [(2,t39568),(4,t39569),(5,t39570),(8,t39571),(9,t39572)])
theorem t19627_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,6,7,0,0,2] [] [] t19627 = true := by
  dsimp only [t19627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39567_ok,t39568_ok,t39569_ok,t39570_ok,t39571_ok,t39572_ok]
  decide +kernel
def t19626 : CertTree := (.branch false t39561 [(2,t39562),(4,t39563),(7,t39564),(8,t39565),(9,t39566)])
theorem t19626_ok : checkTreeNode 12 85 8 [3,1,0,5,0,7,6,0,0,0,2] [] [] t19626 = true := by
  dsimp only [t19626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39561_ok,t39562_ok,t39563_ok,t39564_ok,t39565_ok,t39566_ok]
  decide +kernel
def t19625 : CertTree := (.branch false t39555 [(2,t39556),(5,t39557),(7,t39558),(8,t39559),(9,t39560)])
theorem t19625_ok : checkTreeNode 12 85 8 [3,1,0,5,7,0,6,0,0,0,2] [] [] t19625 = true := by
  dsimp only [t19625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39555_ok,t39556_ok,t39557_ok,t39558_ok,t39559_ok,t39560_ok]
  decide +kernel
def t19624 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t19624_ok : checkTreeNode 12 85 8 [3,1,7,5,0,0,6,0,0,0,2] [] [] t19624 = true := by
  decide +kernel
def t19623 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t19623_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,6,0,0,0,2] [7] [] t19623 = true := by
  decide +kernel
def t9053 : CertTree := (.branch false t19623 [(2,t19624),(4,t19625),(5,t19626),(7,t19627),(8,t19628),(9,t19629)])
theorem t9053_ok : checkTreeNode 12 85 7 [3,1,0,5,0,0,6,0,0,0,2] [] [] t9053 = true := by
  dsimp only [t9053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19623_ok,t19624_ok,t19625_ok,t19626_ok,t19627_ok,t19628_ok,t19629_ok]
  decide +kernel
end Pure12L85
