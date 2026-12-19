import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210551 : CertTree := (.conflictDup 2 5 7 10)
theorem t210551_ok : checkTreeNode 12 85 17 [1,4,16,3,8,10,12,14,6,7,2] [] [] t210551 = true := by
  decide +kernel
def t210550 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210550_ok : checkTreeNode 12 85 17 [1,4,0,3,8,10,12,14,6,7,2] [16] [] t210550 = true := by
  decide +kernel
def t209188 : CertTree := (.branch false t210550 [(2,t210551)])
theorem t209188_ok : checkTreeNode 12 85 16 [1,4,0,3,8,10,12,14,6,7,2] [] [] t209188 = true := by
  dsimp only [t209188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210550_ok,t210551_ok]
  decide +kernel
def t204934 : CertTree := (.conflictDup 3 6 7 10)
theorem t204934_ok : checkTreeNode 12 85 15 [1,4,0,3,8,14,10,12,6,7,2] [] [] t204934 = true := by
  decide +kernel
def t204933 : CertTree := (.conflictDup 2 5 7 10)
theorem t204933_ok : checkTreeNode 12 85 15 [1,4,14,3,8,0,10,12,6,7,2] [] [] t204933 = true := by
  decide +kernel
def t204932 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204932_ok : checkTreeNode 12 85 15 [1,4,0,3,8,0,10,12,6,7,2] [14] [] t204932 = true := by
  decide +kernel
def t204931 : CertTree := (.conflictDup 4 6 7 9)
theorem t204931_ok : checkTreeNode 12 85 15 [1,4,0,3,8,12,10,14,6,7,2] [] [] t204931 = true := by
  decide +kernel
def t204930 : CertTree := (.conflictDup 0 4 5 7)
theorem t204930_ok : checkTreeNode 12 85 15 [1,4,14,3,8,12,10,0,6,7,2] [] [] t204930 = true := by
  decide +kernel
def t204929 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204929_ok : checkTreeNode 12 85 15 [1,4,0,3,8,12,10,0,6,7,2] [14] [] t204929 = true := by
  decide +kernel
def t204928 : CertTree := (.advance 8 11 t209188)
theorem t204928_ok : checkTreeNode 12 85 15 [1,4,0,3,8,10,12,14,6,7,2] [] [] t204928 = true := by
  dsimp only [t204928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209188_ok]
  decide +kernel
def t204927 : CertTree := (.conflictDup 0 4 5 7)
theorem t204927_ok : checkTreeNode 12 85 15 [1,4,14,3,8,10,12,0,6,7,2] [] [] t204927 = true := by
  decide +kernel
def t204926 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204926_ok : checkTreeNode 12 85 15 [1,4,0,3,8,10,12,0,6,7,2] [14] [] t204926 = true := by
  decide +kernel
def t204925 : CertTree := (.conflictDup 5 7 7 10)
theorem t204925_ok : checkTreeNode 12 85 15 [1,4,0,3,8,9,14,7,6,10,2] [] [] t204925 = true := by
  decide +kernel
def t204924 : CertTree := (.conflictDup 1 3 8 11)
theorem t204924_ok : checkTreeNode 12 85 15 [1,4,14,3,8,9,0,7,6,10,2] [] [] t204924 = true := by
  decide +kernel
def t204923 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204923_ok : checkTreeNode 12 85 15 [1,4,0,3,8,9,0,7,6,10,2] [14] [] t204923 = true := by
  decide +kernel
def t193891 : CertTree := (.branch false t204932 [(2,t204933),(5,t204934)])
theorem t193891_ok : checkTreeNode 12 85 14 [1,4,0,3,8,0,10,12,6,7,2] [] [] t193891 = true := by
  dsimp only [t193891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204932_ok,t204933_ok,t204934_ok]
  decide +kernel
def t193890 : CertTree := (.branch false t204929 [(2,t204930),(7,t204931)])
theorem t193890_ok : checkTreeNode 12 85 14 [1,4,0,3,8,12,10,0,6,7,2] [] [] t193890 = true := by
  dsimp only [t193890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204929_ok,t204930_ok,t204931_ok]
  decide +kernel
def t193889 : CertTree := (.branch false t204926 [(2,t204927),(7,t204928)])
theorem t193889_ok : checkTreeNode 12 85 14 [1,4,0,3,8,10,12,0,6,7,2] [] [] t193889 = true := by
  dsimp only [t193889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204926_ok,t204927_ok,t204928_ok]
  decide +kernel
def t193888 : CertTree := (.branch false t204923 [(2,t204924),(6,t204925)])
theorem t193888_ok : checkTreeNode 12 85 14 [1,4,0,3,8,9,0,7,6,10,2] [] [] t193888 = true := by
  dsimp only [t193888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204923_ok,t204924_ok,t204925_ok]
  decide +kernel
def t193887 : CertTree := (.conflictDup 3 6 7 10)
theorem t193887_ok : checkTreeNode 12 85 14 [1,4,0,3,9,13,7,11,6,8,2] [] [] t193887 = true := by
  decide +kernel
def t193886 : CertTree := (.conflictDup 2 4 8 11)
theorem t193886_ok : checkTreeNode 12 85 14 [1,4,13,3,9,0,7,11,6,8,2] [] [] t193886 = true := by
  decide +kernel
def t193885 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193885_ok : checkTreeNode 12 85 14 [1,4,0,3,9,0,7,11,6,8,2] [13] [] t193885 = true := by
  decide +kernel
def t193884 : CertTree := (.conflictDup 4 7 7 10)
theorem t193884_ok : checkTreeNode 12 85 14 [1,4,0,3,9,11,7,13,6,8,2] [] [] t193884 = true := by
  decide +kernel
def t193883 : CertTree := (.conflictDup 2 4 8 11)
theorem t193883_ok : checkTreeNode 12 85 14 [1,4,13,3,9,11,7,0,6,8,2] [] [] t193883 = true := by
  decide +kernel
def t193882 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193882_ok : checkTreeNode 12 85 14 [1,4,0,3,9,11,7,0,6,8,2] [13] [] t193882 = true := by
  decide +kernel
def t193881 : CertTree := (.conflictDup 5 7 7 11)
theorem t193881_ok : checkTreeNode 12 85 14 [1,4,0,3,7,13,12,8,6,9,2] [] [] t193881 = true := by
  decide +kernel
def t193880 : CertTree := (.conflictDup 1 3 8 11)
theorem t193880_ok : checkTreeNode 12 85 14 [1,4,13,3,7,0,12,8,6,9,2] [] [] t193880 = true := by
  decide +kernel
def t193879 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193879_ok : checkTreeNode 12 85 14 [1,4,0,3,7,0,12,8,6,9,2] [13] [] t193879 = true := by
  decide +kernel
def t193878 : CertTree := (.conflictDup 5 7 7 11)
theorem t193878_ok : checkTreeNode 12 85 14 [1,4,0,3,7,12,13,8,6,9,2] [] [] t193878 = true := by
  decide +kernel
def t193877 : CertTree := (.conflictDup 1 3 8 11)
theorem t193877_ok : checkTreeNode 12 85 14 [1,4,13,3,7,12,0,8,6,9,2] [] [] t193877 = true := by
  decide +kernel
def t193876 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t193876_ok : checkTreeNode 12 85 14 [1,4,0,3,7,12,0,8,6,9,2] [13] [] t193876 = true := by
  decide +kernel
def t193875 : CertTree := (.conflictDup 4 6 6 8)
theorem t193875_ok : checkTreeNode 12 85 14 [1,4,0,3,7,13,8,12,6,9,2] [] [] t193875 = true := by
  decide +kernel
def t193874 : CertTree := (.conflictDup 1 3 8 11)
theorem t193874_ok : checkTreeNode 12 85 14 [1,4,13,3,7,0,8,12,6,9,2] [] [] t193874 = true := by
  decide +kernel
def t193873 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193873_ok : checkTreeNode 12 85 14 [1,4,0,3,7,0,8,12,6,9,2] [13] [] t193873 = true := by
  decide +kernel
def t193872 : CertTree := (.conflictDup 3 7 7 11)
theorem t193872_ok : checkTreeNode 12 85 14 [1,4,0,3,7,12,8,13,6,9,2] [] [] t193872 = true := by
  decide +kernel
def t193871 : CertTree := (.conflictDup 1 3 8 11)
theorem t193871_ok : checkTreeNode 12 85 14 [1,4,13,3,7,12,8,0,6,9,2] [] [] t193871 = true := by
  decide +kernel
def t193870 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193870_ok : checkTreeNode 12 85 14 [1,4,0,3,7,12,8,0,6,9,2] [13] [] t193870 = true := by
  decide +kernel
def t171977 : CertTree := (.conflictDup 3 5 8 11)
theorem t171977_ok : checkTreeNode 12 85 13 [1,4,0,3,12,11,8,10,6,7,2] [] [] t171977 = true := by
  decide +kernel
def t171976 : CertTree := (.conflictDup 2 4 8 11)
theorem t171976_ok : checkTreeNode 12 85 13 [1,4,12,3,0,11,8,10,6,7,2] [] [] t171976 = true := by
  decide +kernel
def t171975 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171975_ok : checkTreeNode 12 85 13 [1,4,0,3,0,11,8,10,6,7,2] [12] [] t171975 = true := by
  decide +kernel
def t171974 : CertTree := (.conflictDup 4 6 7 10)
theorem t171974_ok : checkTreeNode 12 85 13 [1,4,0,3,11,12,8,10,6,7,2] [] [] t171974 = true := by
  decide +kernel
def t171973 : CertTree := (.conflictDup 2 4 8 11)
theorem t171973_ok : checkTreeNode 12 85 13 [1,4,12,3,11,0,8,10,6,7,2] [] [] t171973 = true := by
  decide +kernel
def t171972 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171972_ok : checkTreeNode 12 85 13 [1,4,0,3,11,0,8,10,6,7,2] [12] [] t171972 = true := by
  decide +kernel
def t171971 : CertTree := (.conflictDup 3 5 8 11)
theorem t171971_ok : checkTreeNode 12 85 13 [1,4,0,3,12,10,8,11,6,7,2] [] [] t171971 = true := by
  decide +kernel
def t171970 : CertTree := (.conflictDup 2 4 8 11)
theorem t171970_ok : checkTreeNode 12 85 13 [1,4,12,3,0,10,8,11,6,7,2] [] [] t171970 = true := by
  decide +kernel
def t171969 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171969_ok : checkTreeNode 12 85 13 [1,4,0,3,0,10,8,11,6,7,2] [12] [] t171969 = true := by
  decide +kernel
def t171968 : CertTree := (.conflictDup 5 7 7 9)
theorem t171968_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,8,12,6,7,2] [] [] t171968 = true := by
  decide +kernel
def t171967 : CertTree := (.conflictDup 2 4 8 11)
theorem t171967_ok : checkTreeNode 12 85 13 [1,4,12,3,11,10,8,0,6,7,2] [] [] t171967 = true := by
  decide +kernel
def t171966 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171966_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,8,0,6,7,2] [12] [] t171966 = true := by
  decide +kernel
def t171965 : CertTree := (.conflictDup 3 5 8 11)
theorem t171965_ok : checkTreeNode 12 85 13 [1,4,0,3,12,8,11,10,6,7,2] [] [] t171965 = true := by
  decide +kernel
def t171964 : CertTree := (.conflictDup 2 4 8 11)
theorem t171964_ok : checkTreeNode 12 85 13 [1,4,12,3,0,8,11,10,6,7,2] [] [] t171964 = true := by
  decide +kernel
def t171963 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171963_ok : checkTreeNode 12 85 13 [1,4,0,3,0,8,11,10,6,7,2] [12] [] t171963 = true := by
  decide +kernel
def t171962 : CertTree := (.conflictDup 3 6 6 8)
theorem t171962_ok : checkTreeNode 12 85 13 [1,4,0,3,11,8,12,10,6,7,2] [] [] t171962 = true := by
  decide +kernel
def t171961 : CertTree := (.conflictDup 2 4 8 11)
theorem t171961_ok : checkTreeNode 12 85 13 [1,4,12,3,11,8,0,10,6,7,2] [] [] t171961 = true := by
  decide +kernel
def t171960 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171960_ok : checkTreeNode 12 85 13 [1,4,0,3,11,8,0,10,6,7,2] [12] [] t171960 = true := by
  decide +kernel
def t171959 : CertTree := (.conflictDup 3 5 8 11)
theorem t171959_ok : checkTreeNode 12 85 13 [1,4,0,3,12,8,10,11,6,7,2] [] [] t171959 = true := by
  decide +kernel
def t171958 : CertTree := (.conflictDup 2 4 8 11)
theorem t171958_ok : checkTreeNode 12 85 13 [1,4,12,3,0,8,10,11,6,7,2] [] [] t171958 = true := by
  decide +kernel
def t171957 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171957_ok : checkTreeNode 12 85 13 [1,4,0,3,0,8,10,11,6,7,2] [12] [] t171957 = true := by
  decide +kernel
def t171956 : CertTree := (.conflictDup 5 7 7 9)
theorem t171956_ok : checkTreeNode 12 85 13 [1,4,0,3,11,8,10,12,6,7,2] [] [] t171956 = true := by
  decide +kernel
def t171955 : CertTree := (.conflictDup 2 4 8 11)
theorem t171955_ok : checkTreeNode 12 85 13 [1,4,12,3,11,8,10,0,6,7,2] [] [] t171955 = true := by
  decide +kernel
def t171954 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171954_ok : checkTreeNode 12 85 13 [1,4,0,3,11,8,10,0,6,7,2] [12] [] t171954 = true := by
  decide +kernel
def t171953 : CertTree := (.advance 8 10 t193891)
theorem t171953_ok : checkTreeNode 12 85 13 [1,4,0,3,8,0,10,12,6,7,2] [] [] t171953 = true := by
  dsimp only [t171953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193891_ok]
  decide +kernel
def t171952 : CertTree := (.advance 8 10 t193890)
theorem t171952_ok : checkTreeNode 12 85 13 [1,4,0,3,8,12,10,0,6,7,2] [] [] t171952 = true := by
  dsimp only [t171952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193890_ok]
  decide +kernel
def t171951 : CertTree := (.conflictDup 2 4 8 11)
theorem t171951_ok : checkTreeNode 12 85 13 [1,4,12,3,8,0,10,0,6,7,2] [] [] t171951 = true := by
  decide +kernel
def t171950 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t171950_ok : checkTreeNode 12 85 13 [1,4,0,3,8,0,10,0,6,7,2] [12] [] t171950 = true := by
  decide +kernel
def t171949 : CertTree := (.conflictDup 4 6 7 9)
theorem t171949_ok : checkTreeNode 12 85 13 [1,4,0,3,8,10,0,12,6,7,2] [] [] t171949 = true := by
  decide +kernel
def t171948 : CertTree := (.advance 8 10 t193889)
theorem t171948_ok : checkTreeNode 12 85 13 [1,4,0,3,8,10,12,0,6,7,2] [] [] t171948 = true := by
  dsimp only [t171948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193889_ok]
  decide +kernel
def t171947 : CertTree := (.conflictDup 2 4 8 11)
theorem t171947_ok : checkTreeNode 12 85 13 [1,4,12,3,8,10,0,0,6,7,2] [] [] t171947 = true := by
  decide +kernel
def t171946 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t171946_ok : checkTreeNode 12 85 13 [1,4,0,3,8,10,0,0,6,7,2] [12] [] t171946 = true := by
  decide +kernel
def t171945 : CertTree := (.conflictDup 4 6 7 10)
theorem t171945_ok : checkTreeNode 12 85 13 [1,4,0,3,12,9,11,7,6,8,2] [] [] t171945 = true := by
  decide +kernel
def t171944 : CertTree := (.conflictDup 1 3 8 11)
theorem t171944_ok : checkTreeNode 12 85 13 [1,4,12,3,0,9,11,7,6,8,2] [] [] t171944 = true := by
  decide +kernel
def t171943 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171943_ok : checkTreeNode 12 85 13 [1,4,0,3,0,9,11,7,6,8,2] [12] [] t171943 = true := by
  decide +kernel
def t171942 : CertTree := (.advance 7 9 t193888)
theorem t171942_ok : checkTreeNode 12 85 13 [1,4,0,3,8,9,0,7,6,10,2] [] [] t171942 = true := by
  dsimp only [t171942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193888_ok]
  decide +kernel
def t171941 : CertTree := (.branch false t193885 [(2,t193886),(5,t193887)])
theorem t171941_ok : checkTreeNode 12 85 13 [1,4,0,3,9,0,7,11,6,8,2] [] [] t171941 = true := by
  dsimp only [t171941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193885_ok,t193886_ok,t193887_ok]
  decide +kernel
def t171940 : CertTree := (.branch false t193882 [(2,t193883),(7,t193884)])
theorem t171940_ok : checkTreeNode 12 85 13 [1,4,0,3,9,11,7,0,6,8,2] [] [] t171940 = true := by
  dsimp only [t171940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193882_ok,t193883_ok,t193884_ok]
  decide +kernel
def t171939 : CertTree := (.conflictDup 3 5 7 9)
theorem t171939_ok : checkTreeNode 12 85 13 [1,4,0,3,12,7,11,9,6,8,2] [] [] t171939 = true := by
  decide +kernel
def t171938 : CertTree := (.conflictDup 1 3 8 11)
theorem t171938_ok : checkTreeNode 12 85 13 [1,4,12,3,0,7,11,9,6,8,2] [] [] t171938 = true := by
  decide +kernel
def t171937 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171937_ok : checkTreeNode 12 85 13 [1,4,0,3,0,7,11,9,6,8,2] [12] [] t171937 = true := by
  decide +kernel
def t171936 : CertTree := (.branch false t193879 [(2,t193880),(5,t193881)])
theorem t171936_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,12,8,6,9,2] [] [] t171936 = true := by
  dsimp only [t171936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193879_ok,t193880_ok,t193881_ok]
  decide +kernel
def t171935 : CertTree := (.branch false t193876 [(2,t193877),(6,t193878)])
theorem t171935_ok : checkTreeNode 12 85 13 [1,4,0,3,7,12,0,8,6,9,2] [] [] t171935 = true := by
  dsimp only [t171935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193876_ok,t193877_ok,t193878_ok]
  decide +kernel
def t171934 : CertTree := (.conflictDup 0 3 8 11)
theorem t171934_ok : checkTreeNode 12 85 13 [1,4,12,3,7,0,0,8,6,9,2] [] [] t171934 = true := by
  decide +kernel
def t171933 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t171933_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,0,8,6,9,2] [12] [] t171933 = true := by
  decide +kernel
def t171932 : CertTree := (.branch false t193873 [(2,t193874),(5,t193875)])
theorem t171932_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,8,12,6,9,2] [] [] t171932 = true := by
  dsimp only [t171932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193873_ok,t193874_ok,t193875_ok]
  decide +kernel
def t171931 : CertTree := (.branch false t193870 [(2,t193871),(7,t193872)])
theorem t171931_ok : checkTreeNode 12 85 13 [1,4,0,3,7,12,8,0,6,9,2] [] [] t171931 = true := by
  dsimp only [t171931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193870_ok,t193871_ok,t193872_ok]
  decide +kernel
def t171930 : CertTree := (.conflictDup 0 3 8 11)
theorem t171930_ok : checkTreeNode 12 85 13 [1,4,12,3,7,0,8,0,6,9,2] [] [] t171930 = true := by
  decide +kernel
def t171929 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t171929_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,8,0,6,9,2] [12] [] t171929 = true := by
  decide +kernel
def t137320 : CertTree := (.conflictDup 5 7 7 10)
theorem t137320_ok : checkTreeNode 12 85 12 [1,4,0,3,0,11,10,8,6,7,2] [] [] t137320 = true := by
  decide +kernel
def t137319 : CertTree := (.conflictDup 3 5 7 9)
theorem t137319_ok : checkTreeNode 12 85 12 [1,4,0,3,11,0,10,8,6,7,2] [] [] t137319 = true := by
  decide +kernel
def t137318 : CertTree := (.conflictDup 1 3 8 11)
theorem t137318_ok : checkTreeNode 12 85 12 [1,4,11,3,0,0,10,8,6,7,2] [] [] t137318 = true := by
  decide +kernel
def t137317 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137317_ok : checkTreeNode 12 85 12 [1,4,0,3,0,0,10,8,6,7,2] [11] [] t137317 = true := by
  decide +kernel
def t137316 : CertTree := (.conflictDup 5 7 7 10)
theorem t137316_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,11,8,6,7,2] [] [] t137316 = true := by
  decide +kernel
def t137315 : CertTree := (.conflictDup 4 6 7 10)
theorem t137315_ok : checkTreeNode 12 85 12 [1,4,0,3,11,10,0,8,6,7,2] [] [] t137315 = true := by
  decide +kernel
def t137314 : CertTree := (.conflictDup 1 3 8 11)
theorem t137314_ok : checkTreeNode 12 85 12 [1,4,11,3,0,10,0,8,6,7,2] [] [] t137314 = true := by
  decide +kernel
def t137313 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137313_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,0,8,6,7,2] [11] [] t137313 = true := by
  decide +kernel
def t137312 : CertTree := (.branch false t171975 [(2,t171976),(4,t171977)])
theorem t137312_ok : checkTreeNode 12 85 12 [1,4,0,3,0,11,8,10,6,7,2] [] [] t137312 = true := by
  dsimp only [t137312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171975_ok,t171976_ok,t171977_ok]
  decide +kernel
def t137311 : CertTree := (.branch false t171972 [(2,t171973),(5,t171974)])
theorem t137311_ok : checkTreeNode 12 85 12 [1,4,0,3,11,0,8,10,6,7,2] [] [] t137311 = true := by
  dsimp only [t137311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171972_ok,t171973_ok,t171974_ok]
  decide +kernel
def t137310 : CertTree := (.conflictDup 1 3 8 11)
theorem t137310_ok : checkTreeNode 12 85 12 [1,4,11,3,0,0,8,10,6,7,2] [] [] t137310 = true := by
  decide +kernel
def t137309 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137309_ok : checkTreeNode 12 85 12 [1,4,0,3,0,0,8,10,6,7,2] [11] [] t137309 = true := by
  decide +kernel
def t137308 : CertTree := (.branch false t171969 [(2,t171970),(4,t171971)])
theorem t137308_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,8,11,6,7,2] [] [] t137308 = true := by
  dsimp only [t137308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171969_ok,t171970_ok,t171971_ok]
  decide +kernel
def t137307 : CertTree := (.branch false t171966 [(2,t171967),(7,t171968)])
theorem t137307_ok : checkTreeNode 12 85 12 [1,4,0,3,11,10,8,0,6,7,2] [] [] t137307 = true := by
  dsimp only [t137307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171966_ok,t171967_ok,t171968_ok]
  decide +kernel
def t137306 : CertTree := (.conflictDup 1 3 8 11)
theorem t137306_ok : checkTreeNode 12 85 12 [1,4,11,3,0,10,8,0,6,7,2] [] [] t137306 = true := by
  decide +kernel
def t137305 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137305_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,8,0,6,7,2] [11] [] t137305 = true := by
  decide +kernel
def t137304 : CertTree := (.branch false t171963 [(2,t171964),(4,t171965)])
theorem t137304_ok : checkTreeNode 12 85 12 [1,4,0,3,0,8,11,10,6,7,2] [] [] t137304 = true := by
  dsimp only [t137304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171963_ok,t171964_ok,t171965_ok]
  decide +kernel
def t137303 : CertTree := (.branch false t171960 [(2,t171961),(6,t171962)])
theorem t137303_ok : checkTreeNode 12 85 12 [1,4,0,3,11,8,0,10,6,7,2] [] [] t137303 = true := by
  dsimp only [t137303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171960_ok,t171961_ok,t171962_ok]
  decide +kernel
def t137302 : CertTree := (.conflictDup 1 3 8 11)
theorem t137302_ok : checkTreeNode 12 85 12 [1,4,11,3,0,8,0,10,6,7,2] [] [] t137302 = true := by
  decide +kernel
def t137301 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137301_ok : checkTreeNode 12 85 12 [1,4,0,3,0,8,0,10,6,7,2] [11] [] t137301 = true := by
  decide +kernel
def t137300 : CertTree := (.branch false t171957 [(2,t171958),(4,t171959)])
theorem t137300_ok : checkTreeNode 12 85 12 [1,4,0,3,0,8,10,11,6,7,2] [] [] t137300 = true := by
  dsimp only [t137300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171957_ok,t171958_ok,t171959_ok]
  decide +kernel
def t137299 : CertTree := (.branch false t171954 [(2,t171955),(7,t171956)])
theorem t137299_ok : checkTreeNode 12 85 12 [1,4,0,3,11,8,10,0,6,7,2] [] [] t137299 = true := by
  dsimp only [t137299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171954_ok,t171955_ok,t171956_ok]
  decide +kernel
def t137298 : CertTree := (.conflictDup 1 3 8 11)
theorem t137298_ok : checkTreeNode 12 85 12 [1,4,11,3,0,8,10,0,6,7,2] [] [] t137298 = true := by
  decide +kernel
def t137297 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137297_ok : checkTreeNode 12 85 12 [1,4,0,3,0,8,10,0,6,7,2] [11] [] t137297 = true := by
  decide +kernel
def t137296 : CertTree := (.branch false t171950 [(2,t171951),(5,t171952),(7,t171953)])
theorem t137296_ok : checkTreeNode 12 85 12 [1,4,0,3,8,0,10,0,6,7,2] [] [] t137296 = true := by
  dsimp only [t137296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171950_ok,t171951_ok,t171952_ok,t171953_ok]
  decide +kernel
def t137295 : CertTree := (.branch false t171946 [(2,t171947),(6,t171948),(7,t171949)])
theorem t137295_ok : checkTreeNode 12 85 12 [1,4,0,3,8,10,0,0,6,7,2] [] [] t137295 = true := by
  dsimp only [t137295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171946_ok,t171947_ok,t171948_ok,t171949_ok]
  decide +kernel
def t137294 : CertTree := (.branch false t171943 [(2,t171944),(4,t171945)])
theorem t137294_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,11,7,6,8,2] [] [] t137294 = true := by
  dsimp only [t137294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171943_ok,t171944_ok,t171945_ok]
  decide +kernel
def t137293 : CertTree := (.conflictDup 3 5 8 10)
theorem t137293_ok : checkTreeNode 12 85 12 [1,4,0,3,11,9,0,7,6,8,2] [] [] t137293 = true := by
  decide +kernel
def t137292 : CertTree := (.conflictDup 0 3 8 11)
theorem t137292_ok : checkTreeNode 12 85 12 [1,4,11,3,0,9,0,7,6,8,2] [] [] t137292 = true := by
  decide +kernel
def t137291 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137291_ok : checkTreeNode 12 85 12 [1,4,0,3,0,9,0,7,6,8,2] [11] [] t137291 = true := by
  decide +kernel
def t137290 : CertTree := (.advance 9 11 t171942)
theorem t137290_ok : checkTreeNode 12 85 12 [1,4,0,3,8,9,0,7,6,10,2] [] [] t137290 = true := by
  dsimp only [t137290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171942_ok]
  decide +kernel
def t137289 : CertTree := (.advance 3 5 t171941)
theorem t137289_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,7,11,6,8,2] [] [] t137289 = true := by
  dsimp only [t137289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171941_ok]
  decide +kernel
def t137288 : CertTree := (.advance 3 5 t171940)
theorem t137288_ok : checkTreeNode 12 85 12 [1,4,0,3,9,11,7,0,6,8,2] [] [] t137288 = true := by
  dsimp only [t137288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171940_ok]
  decide +kernel
def t137287 : CertTree := (.conflictDup 0 3 8 11)
theorem t137287_ok : checkTreeNode 12 85 12 [1,4,11,3,9,0,7,0,6,8,2] [] [] t137287 = true := by
  decide +kernel
def t137286 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137286_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,7,0,6,8,2] [11] [] t137286 = true := by
  decide +kernel
def t137285 : CertTree := (.branch false t171937 [(2,t171938),(4,t171939)])
theorem t137285_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,11,9,6,8,2] [] [] t137285 = true := by
  dsimp only [t137285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171937_ok,t171938_ok,t171939_ok]
  decide +kernel
def t137284 : CertTree := (.conflictDup 3 5 8 10)
theorem t137284_ok : checkTreeNode 12 85 12 [1,4,0,3,11,7,0,9,6,8,2] [] [] t137284 = true := by
  decide +kernel
def t137283 : CertTree := (.conflictDup 0 3 8 11)
theorem t137283_ok : checkTreeNode 12 85 12 [1,4,11,3,0,7,0,9,6,8,2] [] [] t137283 = true := by
  decide +kernel
def t137282 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137282_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,0,9,6,8,2] [11] [] t137282 = true := by
  decide +kernel
def t137281 : CertTree := (.branch false t171933 [(2,t171934),(5,t171935),(6,t171936)])
theorem t137281_ok : checkTreeNode 12 85 12 [1,4,0,3,7,0,0,8,6,9,2] [] [] t137281 = true := by
  dsimp only [t137281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171933_ok,t171934_ok,t171935_ok,t171936_ok]
  decide +kernel
def t137280 : CertTree := (.conflictDup 3 6 8 11)
theorem t137280_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,0,8,6,11,2] [] [] t137280 = true := by
  decide +kernel
def t137279 : CertTree := (.conflictDup 3 6 6 8)
theorem t137279_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,11,8,6,0,2] [] [] t137279 = true := by
  decide +kernel
def t137278 : CertTree := (.conflictDup 2 4 7 9)
theorem t137278_ok : checkTreeNode 12 85 12 [1,4,11,3,7,9,0,8,6,0,2] [] [] t137278 = true := by
  decide +kernel
def t137277 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t137277_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,0,8,6,0,2] [11] [] t137277 = true := by
  decide +kernel
def t137276 : CertTree := (.branch false t171929 [(2,t171930),(5,t171931),(7,t171932)])
theorem t137276_ok : checkTreeNode 12 85 12 [1,4,0,3,7,0,8,0,6,9,2] [] [] t137276 = true := by
  dsimp only [t137276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171929_ok,t171930_ok,t171931_ok,t171932_ok]
  decide +kernel
def t137275 : CertTree := (.conflictDup 3 6 8 11)
theorem t137275_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,8,0,6,11,2] [] [] t137275 = true := by
  decide +kernel
def t137274 : CertTree := (.conflictDup 5 7 7 9)
theorem t137274_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,8,11,6,0,2] [] [] t137274 = true := by
  decide +kernel
def t137273 : CertTree := (.conflictDup 0 3 4 6)
theorem t137273_ok : checkTreeNode 12 85 12 [1,4,11,3,7,9,8,0,6,0,2] [] [] t137273 = true := by
  decide +kernel
def t137272 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t137272_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,8,0,6,0,2] [11] [] t137272 = true := by
  decide +kernel
def t137271 : CertTree := (.conflictDup 5 7 8 10)
theorem t137271_ok : checkTreeNode 12 85 12 [1,4,0,3,7,8,9,0,6,11,2] [] [] t137271 = true := by
  decide +kernel
def t137270 : CertTree := (.conflictDup 5 7 7 9)
theorem t137270_ok : checkTreeNode 12 85 12 [1,4,0,3,7,8,9,11,6,0,2] [] [] t137270 = true := by
  decide +kernel
def t137269 : CertTree := (.conflictDup 1 3 4 6)
theorem t137269_ok : checkTreeNode 12 85 12 [1,4,11,3,7,8,9,0,6,0,2] [] [] t137269 = true := by
  decide +kernel
def t137268 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t137268_ok : checkTreeNode 12 85 12 [1,4,0,3,7,8,9,0,6,0,2] [11] [] t137268 = true := by
  decide +kernel
def t98869 : CertTree := (.branch false t137317 [(2,t137318),(4,t137319),(5,t137320)])
theorem t98869_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,10,8,6,7,2] [] [] t98869 = true := by
  dsimp only [t98869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137317_ok,t137318_ok,t137319_ok,t137320_ok]
  decide +kernel
def t98868 : CertTree := (.branch false t137313 [(2,t137314),(4,t137315),(6,t137316)])
theorem t98868_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,0,8,6,7,2] [] [] t98868 = true := by
  dsimp only [t98868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137313_ok,t137314_ok,t137315_ok,t137316_ok]
  decide +kernel
def t98867 : CertTree := (.conflictDup 3 5 8 10)
theorem t98867_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,0,8,6,7,2] [] [] t98867 = true := by
  decide +kernel
def t98866 : CertTree := (.conflictDup 0 3 8 11)
theorem t98866_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,0,8,6,7,2] [] [] t98866 = true := by
  decide +kernel
def t98865 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t98865_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,0,8,6,7,2] [10] [] t98865 = true := by
  decide +kernel
def t98864 : CertTree := (.branch false t137309 [(2,t137310),(4,t137311),(5,t137312)])
theorem t98864_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,8,10,6,7,2] [] [] t98864 = true := by
  dsimp only [t98864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137309_ok,t137310_ok,t137311_ok,t137312_ok]
  decide +kernel
def t98863 : CertTree := (.branch false t137305 [(2,t137306),(4,t137307),(7,t137308)])
theorem t98863_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,8,0,6,7,2] [] [] t98863 = true := by
  dsimp only [t98863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137305_ok,t137306_ok,t137307_ok,t137308_ok]
  decide +kernel
def t98862 : CertTree := (.conflictDup 3 5 8 10)
theorem t98862_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,8,0,6,7,2] [] [] t98862 = true := by
  decide +kernel
def t98861 : CertTree := (.conflictDup 0 3 8 11)
theorem t98861_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,8,0,6,7,2] [] [] t98861 = true := by
  decide +kernel
def t98860 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t98860_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,8,0,6,7,2] [10] [] t98860 = true := by
  decide +kernel
def t98859 : CertTree := (.branch false t137301 [(2,t137302),(4,t137303),(6,t137304)])
theorem t98859_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,0,10,6,7,2] [] [] t98859 = true := by
  dsimp only [t98859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137301_ok,t137302_ok,t137303_ok,t137304_ok]
  decide +kernel
def t98858 : CertTree := (.branch false t137297 [(2,t137298),(4,t137299),(7,t137300)])
theorem t98858_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,10,0,6,7,2] [] [] t98858 = true := by
  dsimp only [t98858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137297_ok,t137298_ok,t137299_ok,t137300_ok]
  decide +kernel
def t98857 : CertTree := (.conflictDup 3 5 8 10)
theorem t98857_ok : checkTreeNode 12 85 11 [1,4,0,3,10,8,0,0,6,7,2] [] [] t98857 = true := by
  decide +kernel
def t98856 : CertTree := (.conflictDup 0 3 8 11)
theorem t98856_ok : checkTreeNode 12 85 11 [1,4,10,3,0,8,0,0,6,7,2] [] [] t98856 = true := by
  decide +kernel
def t98855 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t98855_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,0,0,6,7,2] [10] [] t98855 = true := by
  decide +kernel
def t98854 : CertTree := (.dual 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] [])
theorem t98854_ok : checkTreeNode 12 85 11 [1,4,0,3,8,0,0,10,6,7,2] [] [] t98854 = true := by
  decide +kernel
def t98853 : CertTree := (.advance 3 5 t137296)
theorem t98853_ok : checkTreeNode 12 85 11 [1,4,0,3,8,0,10,0,6,7,2] [] [] t98853 = true := by
  dsimp only [t98853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137296_ok]
  decide +kernel
def t98852 : CertTree := (.advance 3 5 t137295)
theorem t98852_ok : checkTreeNode 12 85 11 [1,4,0,3,8,10,0,0,6,7,2] [] [] t98852 = true := by
  dsimp only [t98852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137295_ok]
  decide +kernel
def t98851 : CertTree := (.conflictDup 0 3 8 11)
theorem t98851_ok : checkTreeNode 12 85 11 [1,4,10,3,8,0,0,0,6,7,2] [] [] t98851 = true := by
  decide +kernel
def t98850 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t98850_ok : checkTreeNode 12 85 11 [1,4,0,3,8,0,0,0,6,7,2] [10] [] t98850 = true := by
  decide +kernel
def t98849 : CertTree := (.branch false t137291 [(2,t137292),(4,t137293),(6,t137294)])
theorem t98849_ok : checkTreeNode 12 85 11 [1,4,0,3,0,9,0,7,6,8,2] [] [] t98849 = true := by
  dsimp only [t98849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137291_ok,t137292_ok,t137293_ok,t137294_ok]
  decide +kernel
def t98848 : CertTree := (.conflictDup 6 8 8 11)
theorem t98848_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,10,7,6,9,2] [] [] t98848 = true := by
  decide +kernel
def t98847 : CertTree := (.conflictDup 3 5 7 9)
theorem t98847_ok : checkTreeNode 12 85 11 [1,4,0,3,10,8,0,7,6,9,2] [] [] t98847 = true := by
  decide +kernel
def t98846 : CertTree := (.conflictDup 1 4 8 11)
theorem t98846_ok : checkTreeNode 12 85 11 [1,4,10,3,0,8,0,7,6,9,2] [] [] t98846 = true := by
  decide +kernel
def t98845 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98845_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,0,7,6,9,2] [10] [] t98845 = true := by
  decide +kernel
def t98844 : CertTree := (.conflictDup 6 8 8 10)
theorem t98844_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,9,7,6,10,2] [] [] t98844 = true := by
  decide +kernel
def t98843 : CertTree := (.conflictDup 3 5 7 9)
theorem t98843_ok : checkTreeNode 12 85 11 [1,4,0,3,10,8,9,7,6,0,2] [] [] t98843 = true := by
  decide +kernel
def t98842 : CertTree := (.conflictDup 2 4 7 9)
theorem t98842_ok : checkTreeNode 12 85 11 [1,4,10,3,0,8,9,7,6,0,2] [] [] t98842 = true := by
  decide +kernel
def t98841 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t98841_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,9,7,6,0,2] [10] [] t98841 = true := by
  decide +kernel
def t98840 : CertTree := (.conflictDup 3 5 9 11)
theorem t98840_ok : checkTreeNode 12 85 11 [1,4,0,3,9,8,0,7,6,10,2] [] [] t98840 = true := by
  decide +kernel
def t98839 : CertTree := (.conflictDup 4 6 6 8)
theorem t98839_ok : checkTreeNode 12 85 11 [1,4,0,3,9,8,10,7,6,0,2] [] [] t98839 = true := by
  decide +kernel
def t98838 : CertTree := (.conflictDup 2 4 7 9)
theorem t98838_ok : checkTreeNode 12 85 11 [1,4,10,3,9,8,0,7,6,0,2] [] [] t98838 = true := by
  decide +kernel
def t98837 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t98837_ok : checkTreeNode 12 85 11 [1,4,0,3,9,8,0,7,6,0,2] [10] [] t98837 = true := by
  decide +kernel
def t98836 : CertTree := (.advance 3 5 t137290)
theorem t98836_ok : checkTreeNode 12 85 11 [1,4,0,3,8,9,0,7,6,10,2] [] [] t98836 = true := by
  dsimp only [t98836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137290_ok]
  decide +kernel
def t98835 : CertTree := (.conflictDup 4 6 6 8)
theorem t98835_ok : checkTreeNode 12 85 11 [1,4,0,3,8,9,10,7,6,0,2] [] [] t98835 = true := by
  decide +kernel
def t98834 : CertTree := (.conflictDup 2 4 7 9)
theorem t98834_ok : checkTreeNode 12 85 11 [1,4,10,3,8,9,0,7,6,0,2] [] [] t98834 = true := by
  decide +kernel
def t98833 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t98833_ok : checkTreeNode 12 85 11 [1,4,0,3,8,9,0,7,6,0,2] [10] [] t98833 = true := by
  decide +kernel
def t98832 : CertTree := (.branch false t137286 [(2,t137287),(5,t137288),(7,t137289)])
theorem t98832_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,7,0,6,8,2] [] [] t98832 = true := by
  dsimp only [t98832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137286_ok,t137287_ok,t137288_ok,t137289_ok]
  decide +kernel
def t98831 : CertTree := (.conflictDup 3 5 9 11)
theorem t98831_ok : checkTreeNode 12 85 11 [1,4,0,3,9,8,7,0,6,10,2] [] [] t98831 = true := by
  decide +kernel
def t98830 : CertTree := (.conflictDup 4 6 6 8)
theorem t98830_ok : checkTreeNode 12 85 11 [1,4,0,3,9,8,7,10,6,0,2] [] [] t98830 = true := by
  decide +kernel
def t98829 : CertTree := (.conflictDup 0 3 5 7)
theorem t98829_ok : checkTreeNode 12 85 11 [1,4,10,3,9,8,7,0,6,0,2] [] [] t98829 = true := by
  decide +kernel
def t98828 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t98828_ok : checkTreeNode 12 85 11 [1,4,0,3,9,8,7,0,6,0,2] [10] [] t98828 = true := by
  decide +kernel
def t98827 : CertTree := (.conflictDup 5 7 8 10)
theorem t98827_ok : checkTreeNode 12 85 11 [1,4,0,3,8,9,7,0,6,10,2] [] [] t98827 = true := by
  decide +kernel
def t98826 : CertTree := (.conflictDup 5 7 7 9)
theorem t98826_ok : checkTreeNode 12 85 11 [1,4,0,3,8,9,7,10,6,0,2] [] [] t98826 = true := by
  decide +kernel
def t98825 : CertTree := (.conflictDup 1 4 4 6)
theorem t98825_ok : checkTreeNode 12 85 11 [1,4,10,3,8,9,7,0,6,0,2] [] [] t98825 = true := by
  decide +kernel
def t98824 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t98824_ok : checkTreeNode 12 85 11 [1,4,0,3,8,9,7,0,6,0,2] [10] [] t98824 = true := by
  decide +kernel
def t98823 : CertTree := (.branch false t137282 [(2,t137283),(4,t137284),(6,t137285)])
theorem t98823_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,0,9,6,8,2] [] [] t98823 = true := by
  dsimp only [t98823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137282_ok,t137283_ok,t137284_ok,t137285_ok]
  decide +kernel
def t98822 : CertTree := (.conflictDup 5 7 8 11)
theorem t98822_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,10,8,6,9,2] [] [] t98822 = true := by
  decide +kernel
def t98821 : CertTree := (.conflictDup 4 6 8 11)
theorem t98821_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,0,8,6,9,2] [] [] t98821 = true := by
  decide +kernel
def t98820 : CertTree := (.conflictDup 1 4 8 11)
theorem t98820_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,0,8,6,9,2] [] [] t98820 = true := by
  decide +kernel
def t98819 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98819_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,0,8,6,9,2] [10] [] t98819 = true := by
  decide +kernel
def t98818 : CertTree := (.conflictDup 5 7 8 10)
theorem t98818_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,9,8,6,10,2] [] [] t98818 = true := by
  decide +kernel
def t98817 : CertTree := (.conflictDup 4 6 6 8)
theorem t98817_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,9,8,6,0,2] [] [] t98817 = true := by
  decide +kernel
def t98816 : CertTree := (.conflictDup 1 3 7 9)
theorem t98816_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,9,8,6,0,2] [] [] t98816 = true := by
  decide +kernel
def t98815 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t98815_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,9,8,6,0,2] [10] [] t98815 = true := by
  decide +kernel
def t98814 : CertTree := (.conflictDup 3 5 9 11)
theorem t98814_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,0,8,6,10,2] [] [] t98814 = true := by
  decide +kernel
def t98813 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c5a8c34518828c2)] [])
theorem t98813_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,10,8,6,0,2] [] [] t98813 = true := by
  decide +kernel
def t98812 : CertTree := (.conflictDup 1 3 7 9)
theorem t98812_ok : checkTreeNode 12 85 11 [1,4,10,3,9,7,0,8,6,0,2] [] [] t98812 = true := by
  decide +kernel
def t98811 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t98811_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,0,8,6,0,2] [10] [] t98811 = true := by
  decide +kernel
def t98810 : CertTree := (.conflictDup 3 5 9 11)
theorem t98810_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,8,0,6,10,2] [] [] t98810 = true := by
  decide +kernel
def t98809 : CertTree := (.conflictDup 4 6 7 9)
theorem t98809_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,8,10,6,0,2] [] [] t98809 = true := by
  decide +kernel
def t98808 : CertTree := (.conflictDup 0 3 5 7)
theorem t98808_ok : checkTreeNode 12 85 11 [1,4,10,3,9,7,8,0,6,0,2] [] [] t98808 = true := by
  decide +kernel
def t98807 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t98807_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,8,0,6,0,2] [10] [] t98807 = true := by
  decide +kernel
def t98806 : CertTree := (.conflictDup 3 6 8 11)
theorem t98806_ok : checkTreeNode 12 85 11 [1,4,0,3,8,7,9,0,6,10,2] [] [] t98806 = true := by
  decide +kernel
def t98805 : CertTree := (.conflictDup 5 7 7 9)
theorem t98805_ok : checkTreeNode 12 85 11 [1,4,0,3,8,7,9,10,6,0,2] [] [] t98805 = true := by
  decide +kernel
def t98804 : CertTree := (.conflictDup 0 3 4 6)
theorem t98804_ok : checkTreeNode 12 85 11 [1,4,10,3,8,7,9,0,6,0,2] [] [] t98804 = true := by
  decide +kernel
def t98803 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t98803_ok : checkTreeNode 12 85 11 [1,4,0,3,8,7,9,0,6,0,2] [10] [] t98803 = true := by
  decide +kernel
def t98802 : CertTree := (.advance 9 11 t137281)
theorem t98802_ok : checkTreeNode 12 85 11 [1,4,0,3,7,0,0,8,6,9,2] [] [] t98802 = true := by
  dsimp only [t98802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137281_ok]
  decide +kernel
def t98801 : CertTree := (.branch false t137277 [(2,t137278),(6,t137279),(9,t137280)])
theorem t98801_ok : checkTreeNode 12 85 11 [1,4,0,3,7,9,0,8,6,0,2] [] [] t98801 = true := by
  dsimp only [t98801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137277_ok,t137278_ok,t137279_ok,t137280_ok]
  decide +kernel
def t98800 : CertTree := (.advance 9 11 t137276)
theorem t98800_ok : checkTreeNode 12 85 11 [1,4,0,3,7,0,8,0,6,9,2] [] [] t98800 = true := by
  dsimp only [t98800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137276_ok]
  decide +kernel
def t98799 : CertTree := (.branch false t137272 [(2,t137273),(7,t137274),(9,t137275)])
theorem t98799_ok : checkTreeNode 12 85 11 [1,4,0,3,7,9,8,0,6,0,2] [] [] t98799 = true := by
  dsimp only [t98799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137272_ok,t137273_ok,t137274_ok,t137275_ok]
  decide +kernel
def t98798 : CertTree := (.branch false t137268 [(2,t137269),(7,t137270),(9,t137271)])
theorem t98798_ok : checkTreeNode 12 85 11 [1,4,0,3,7,8,9,0,6,0,2] [] [] t98798 = true := by
  dsimp only [t98798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137268_ok,t137269_ok,t137270_ok,t137271_ok]
  decide +kernel
def t60965 : CertTree := (.branch false t98865 [(2,t98866),(4,t98867),(5,t98868),(6,t98869)])
theorem t60965_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,0,8,6,7,2] [] [] t60965 = true := by
  dsimp only [t60965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98865_ok,t98866_ok,t98867_ok,t98868_ok,t98869_ok]
  decide +kernel
def t60964 : CertTree := (.branch false t98860 [(2,t98861),(4,t98862),(5,t98863),(7,t98864)])
theorem t60964_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,8,0,6,7,2] [] [] t60964 = true := by
  dsimp only [t60964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98860_ok,t98861_ok,t98862_ok,t98863_ok,t98864_ok]
  decide +kernel
def t60963 : CertTree := (.branch false t98855 [(2,t98856),(4,t98857),(6,t98858),(7,t98859)])
theorem t60963_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,0,0,6,7,2] [] [] t60963 = true := by
  dsimp only [t60963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98855_ok,t98856_ok,t98857_ok,t98858_ok,t98859_ok]
  decide +kernel
def t60962 : CertTree := (.branch false t98850 [(2,t98851),(5,t98852),(6,t98853),(7,t98854)])
theorem t60962_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,0,0,6,7,2] [] [] t60962 = true := by
  dsimp only [t60962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98850_ok,t98851_ok,t98852_ok,t98853_ok,t98854_ok]
  decide +kernel
def t60961 : CertTree := (.conflictDup 6 8 8 11)
theorem t60961_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,9,7,6,8,2] [] [] t60961 = true := by
  decide +kernel
def t60960 : CertTree := (.advance 9 11 t98849)
theorem t60960_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,0,7,6,8,2] [] [] t60960 = true := by
  dsimp only [t60960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98849_ok]
  decide +kernel
def t60959 : CertTree := (.dual 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] [])
theorem t60959_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,0,7,6,8,2] [] [] t60959 = true := by
  decide +kernel
def t60958 : CertTree := (.conflictDup 1 4 8 11)
theorem t60958_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,0,7,6,8,2] [] [] t60958 = true := by
  decide +kernel
def t60957 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t60957_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,0,7,6,8,2] [9] [] t60957 = true := by
  decide +kernel
def t60956 : CertTree := (.conflictDup 6 8 8 10)
theorem t60956_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,8,7,6,9,2] [] [] t60956 = true := by
  decide +kernel
def t60955 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t60955_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,8,7,6,0,2] [] [] t60955 = true := by
  decide +kernel
def t60954 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t60954_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,8,7,6,0,2] [] [] t60954 = true := by
  decide +kernel
def t60953 : CertTree := (.conflictDup 1 3 7 9)
theorem t60953_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,8,7,6,0,2] [] [] t60953 = true := by
  decide +kernel
def t60952 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t60952_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,8,7,6,0,2] [9] [] t60952 = true := by
  decide +kernel
def t60951 : CertTree := (.branch false t98845 [(2,t98846),(4,t98847),(6,t98848)])
theorem t60951_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,0,7,6,9,2] [] [] t60951 = true := by
  dsimp only [t60951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98845_ok,t98846_ok,t98847_ok,t98848_ok]
  decide +kernel
def t60950 : CertTree := (.branch false t98841 [(2,t98842),(4,t98843),(9,t98844)])
theorem t60950_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,9,7,6,0,2] [] [] t60950 = true := by
  dsimp only [t60950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98841_ok,t98842_ok,t98843_ok,t98844_ok]
  decide +kernel
def t60949 : CertTree := (.branch false t98837 [(2,t98838),(6,t98839),(9,t98840)])
theorem t60949_ok : checkTreeNode 12 85 10 [1,4,0,3,9,8,0,7,6,0,2] [] [] t60949 = true := by
  dsimp only [t60949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98837_ok,t98838_ok,t98839_ok,t98840_ok]
  decide +kernel
def t60948 : CertTree := (.conflictDup 1 3 7 9)
theorem t60948_ok : checkTreeNode 12 85 10 [1,4,9,3,0,8,0,7,6,0,2] [] [] t60948 = true := by
  decide +kernel
def t60947 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t60947_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,0,7,6,0,2] [9] [] t60947 = true := by
  decide +kernel
def t60946 : CertTree := (.conflictDup 3 5 9 11)
theorem t60946_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,0,7,6,9,2] [] [] t60946 = true := by
  decide +kernel
def t60945 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t60945_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,9,7,6,0,2] [] [] t60945 = true := by
  decide +kernel
def t60944 : CertTree := (.branch false t98833 [(2,t98834),(6,t98835),(9,t98836)])
theorem t60944_ok : checkTreeNode 12 85 10 [1,4,0,3,8,9,0,7,6,0,2] [] [] t60944 = true := by
  dsimp only [t60944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98833_ok,t98834_ok,t98835_ok,t98836_ok]
  decide +kernel
def t60943 : CertTree := (.conflictDup 1 3 7 9)
theorem t60943_ok : checkTreeNode 12 85 10 [1,4,9,3,8,0,0,7,6,0,2] [] [] t60943 = true := by
  decide +kernel
def t60942 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t60942_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,0,7,6,0,2] [9] [] t60942 = true := by
  decide +kernel
def t60941 : CertTree := (.conflictDup 6 8 8 11)
theorem t60941_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,9,6,8,2] [] [] t60941 = true := by
  decide +kernel
def t60940 : CertTree := (.conflictDup 5 7 8 11)
theorem t60940_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,7,0,6,8,2] [] [] t60940 = true := by
  decide +kernel
def t60939 : CertTree := (.advance 9 11 t98832)
theorem t60939_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,7,0,6,8,2] [] [] t60939 = true := by
  dsimp only [t60939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98832_ok]
  decide +kernel
def t60938 : CertTree := (.conflictDup 1 4 8 11)
theorem t60938_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,7,0,6,8,2] [] [] t60938 = true := by
  decide +kernel
def t60937 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t60937_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,0,6,8,2] [9] [] t60937 = true := by
  decide +kernel
def t60936 : CertTree := (.conflictDup 6 8 8 10)
theorem t60936_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,8,6,9,2] [] [] t60936 = true := by
  decide +kernel
def t60935 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t60935_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,7,8,6,0,2] [] [] t60935 = true := by
  decide +kernel
def t60934 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t60934_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,7,8,6,0,2] [] [] t60934 = true := by
  decide +kernel
def t60933 : CertTree := (.conflictDup 0 3 7 9)
theorem t60933_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,7,8,6,0,2] [] [] t60933 = true := by
  decide +kernel
def t60932 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t60932_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,7,8,6,0,2] [9] [] t60932 = true := by
  decide +kernel
def t60931 : CertTree := (.conflictDup 5 7 8 10)
theorem t60931_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,7,0,6,9,2] [] [] t60931 = true := by
  decide +kernel
def t60930 : CertTree := (.conflictDup 5 7 7 9)
theorem t60930_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,7,9,6,0,2] [] [] t60930 = true := by
  decide +kernel
def t60929 : CertTree := (.branch false t98828 [(2,t98829),(7,t98830),(9,t98831)])
theorem t60929_ok : checkTreeNode 12 85 10 [1,4,0,3,9,8,7,0,6,0,2] [] [] t60929 = true := by
  dsimp only [t60929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98828_ok,t98829_ok,t98830_ok,t98831_ok]
  decide +kernel
def t60928 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t60928_ok : checkTreeNode 12 85 10 [1,4,9,3,0,8,7,0,6,0,2] [] [] t60928 = true := by
  decide +kernel
def t60927 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t60927_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,7,0,6,0,2] [9] [] t60927 = true := by
  decide +kernel
def t60926 : CertTree := (.conflictDup 3 5 9 11)
theorem t60926_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,7,0,6,9,2] [] [] t60926 = true := by
  decide +kernel
def t60925 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t60925_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,7,9,6,0,2] [] [] t60925 = true := by
  decide +kernel
def t60924 : CertTree := (.branch false t98824 [(2,t98825),(7,t98826),(9,t98827)])
theorem t60924_ok : checkTreeNode 12 85 10 [1,4,0,3,8,9,7,0,6,0,2] [] [] t60924 = true := by
  dsimp only [t60924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98824_ok,t98825_ok,t98826_ok,t98827_ok]
  decide +kernel
def t60923 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t60923_ok : checkTreeNode 12 85 10 [1,4,9,3,8,0,7,0,6,0,2] [] [] t60923 = true := by
  decide +kernel
def t60922 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t60922_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,7,0,6,0,2] [9] [] t60922 = true := by
  decide +kernel
def t60921 : CertTree := (.advance 9 11 t98823)
theorem t60921_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,9,6,8,2] [] [] t60921 = true := by
  dsimp only [t60921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98823_ok]
  decide +kernel
def t60920 : CertTree := (.conflictDup 5 7 8 11)
theorem t60920_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,9,0,6,8,2] [] [] t60920 = true := by
  decide +kernel
def t60919 : CertTree := (.conflictDup 4 6 8 11)
theorem t60919_ok : checkTreeNode 12 85 10 [1,4,0,3,9,7,0,0,6,8,2] [] [] t60919 = true := by
  decide +kernel
def t60918 : CertTree := (.conflictDup 1 4 8 11)
theorem t60918_ok : checkTreeNode 12 85 10 [1,4,9,3,0,7,0,0,6,8,2] [] [] t60918 = true := by
  decide +kernel
def t60917 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t60917_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,0,6,8,2] [9] [] t60917 = true := by
  decide +kernel
def t60916 : CertTree := (.branch false t98819 [(2,t98820),(4,t98821),(6,t98822)])
theorem t60916_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,8,6,9,2] [] [] t60916 = true := by
  dsimp only [t60916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98819_ok,t98820_ok,t98821_ok,t98822_ok]
  decide +kernel
def t60915 : CertTree := (.branch false t98815 [(2,t98816),(4,t98817),(9,t98818)])
theorem t60915_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,9,8,6,0,2] [] [] t60915 = true := by
  dsimp only [t60915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98815_ok,t98816_ok,t98817_ok,t98818_ok]
  decide +kernel
def t60914 : CertTree := (.branch false t98811 [(2,t98812),(6,t98813),(9,t98814)])
theorem t60914_ok : checkTreeNode 12 85 10 [1,4,0,3,9,7,0,8,6,0,2] [] [] t60914 = true := by
  dsimp only [t60914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98811_ok,t98812_ok,t98813_ok,t98814_ok]
  decide +kernel
def t60913 : CertTree := (.conflictDup 0 3 7 9)
theorem t60913_ok : checkTreeNode 12 85 10 [1,4,9,3,0,7,0,8,6,0,2] [] [] t60913 = true := by
  decide +kernel
def t60912 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t60912_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,8,6,0,2] [9] [] t60912 = true := by
  decide +kernel
def t60911 : CertTree := (.conflictDup 5 7 8 10)
theorem t60911_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,8,0,6,9,2] [] [] t60911 = true := by
  decide +kernel
def t60910 : CertTree := (.conflictDup 5 7 7 9)
theorem t60910_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,8,9,6,0,2] [] [] t60910 = true := by
  decide +kernel
def t60909 : CertTree := (.branch false t98807 [(2,t98808),(7,t98809),(9,t98810)])
theorem t60909_ok : checkTreeNode 12 85 10 [1,4,0,3,9,7,8,0,6,0,2] [] [] t60909 = true := by
  dsimp only [t60909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98807_ok,t98808_ok,t98809_ok,t98810_ok]
  decide +kernel
def t60908 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t60908_ok : checkTreeNode 12 85 10 [1,4,9,3,0,7,8,0,6,0,2] [] [] t60908 = true := by
  decide +kernel
def t60907 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t60907_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,8,0,6,0,2] [9] [] t60907 = true := by
  decide +kernel
def t60906 : CertTree := (.conflictDup 3 5 9 11)
theorem t60906_ok : checkTreeNode 12 85 10 [1,4,0,3,8,7,0,0,6,9,2] [] [] t60906 = true := by
  decide +kernel
def t60905 : CertTree := (.conflictDup 4 6 7 9)
theorem t60905_ok : checkTreeNode 12 85 10 [1,4,0,3,8,7,0,9,6,0,2] [] [] t60905 = true := by
  decide +kernel
def t60904 : CertTree := (.branch false t98803 [(2,t98804),(7,t98805),(9,t98806)])
theorem t60904_ok : checkTreeNode 12 85 10 [1,4,0,3,8,7,9,0,6,0,2] [] [] t60904 = true := by
  dsimp only [t60904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98803_ok,t98804_ok,t98805_ok,t98806_ok]
  decide +kernel
def t60903 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t60903_ok : checkTreeNode 12 85 10 [1,4,9,3,8,7,0,0,6,0,2] [] [] t60903 = true := by
  decide +kernel
def t60902 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t60902_ok : checkTreeNode 12 85 10 [1,4,0,3,8,7,0,0,6,0,2] [9] [] t60902 = true := by
  decide +kernel
def t60901 : CertTree := (.advance 3 5 t98802)
theorem t60901_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,0,8,6,9,2] [] [] t60901 = true := by
  dsimp only [t60901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98802_ok]
  decide +kernel
def t60900 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t60900_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,9,8,6,0,2] [] [] t60900 = true := by
  decide +kernel
def t60899 : CertTree := (.advance 3 5 t98801)
theorem t60899_ok : checkTreeNode 12 85 10 [1,4,0,3,7,9,0,8,6,0,2] [] [] t60899 = true := by
  dsimp only [t60899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98801_ok]
  decide +kernel
def t60898 : CertTree := (.conflictDup 0 3 7 9)
theorem t60898_ok : checkTreeNode 12 85 10 [1,4,9,3,7,0,0,8,6,0,2] [] [] t60898 = true := by
  decide +kernel
def t60897 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t60897_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,0,8,6,0,2] [9] [] t60897 = true := by
  decide +kernel
def t60896 : CertTree := (.advance 3 5 t98800)
theorem t60896_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,8,0,6,9,2] [] [] t60896 = true := by
  dsimp only [t60896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98800_ok]
  decide +kernel
def t60895 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t60895_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,8,9,6,0,2] [] [] t60895 = true := by
  decide +kernel
def t60894 : CertTree := (.advance 3 5 t98799)
theorem t60894_ok : checkTreeNode 12 85 10 [1,4,0,3,7,9,8,0,6,0,2] [] [] t60894 = true := by
  dsimp only [t60894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98799_ok]
  decide +kernel
def t60893 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t60893_ok : checkTreeNode 12 85 10 [1,4,9,3,7,0,8,0,6,0,2] [] [] t60893 = true := by
  decide +kernel
def t60892 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t60892_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,8,0,6,0,2] [9] [] t60892 = true := by
  decide +kernel
def t60891 : CertTree := (.conflictDup 4 6 8 10)
theorem t60891_ok : checkTreeNode 12 85 10 [1,4,0,3,7,8,0,0,6,9,2] [] [] t60891 = true := by
  decide +kernel
def t60890 : CertTree := (.conflictDup 4 6 7 9)
theorem t60890_ok : checkTreeNode 12 85 10 [1,4,0,3,7,8,0,9,6,0,2] [] [] t60890 = true := by
  decide +kernel
def t60889 : CertTree := (.advance 3 5 t98798)
theorem t60889_ok : checkTreeNode 12 85 10 [1,4,0,3,7,8,9,0,6,0,2] [] [] t60889 = true := by
  dsimp only [t60889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98798_ok]
  decide +kernel
def t60888 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t60888_ok : checkTreeNode 12 85 10 [1,4,9,3,7,8,0,0,6,0,2] [] [] t60888 = true := by
  decide +kernel
def t60887 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t60887_ok : checkTreeNode 12 85 10 [1,4,0,3,7,8,0,0,6,0,2] [9] [] t60887 = true := by
  decide +kernel
def t32349 : CertTree := (.advance 9 11 t60965)
theorem t32349_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,0,8,6,7,2] [] [] t32349 = true := by
  dsimp only [t32349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60965_ok]
  decide +kernel
def t32348 : CertTree := (.advance 9 11 t60964)
theorem t32348_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,8,0,6,7,2] [] [] t32348 = true := by
  dsimp only [t32348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60964_ok]
  decide +kernel
def t32347 : CertTree := (.advance 9 11 t60963)
theorem t32347_ok : checkTreeNode 12 85 9 [1,4,0,3,0,8,0,0,6,7,2] [] [] t32347 = true := by
  dsimp only [t32347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60963_ok]
  decide +kernel
def t32346 : CertTree := (.advance 9 11 t60962)
theorem t32346_ok : checkTreeNode 12 85 9 [1,4,0,3,8,0,0,0,6,7,2] [] [] t32346 = true := by
  dsimp only [t32346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60962_ok]
  decide +kernel
def t32345 : CertTree := (.conflictDup 1 4 8 11)
theorem t32345_ok : checkTreeNode 12 85 9 [1,4,8,3,0,0,0,0,6,7,2] [] [] t32345 = true := by
  decide +kernel
def t32344 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t32344_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,0,0,6,7,2] [8] [] t32344 = true := by
  decide +kernel
def t32343 : CertTree := (.branch false t60957 [(2,t60958),(4,t60959),(5,t60960),(6,t60961)])
theorem t32343_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,0,7,6,8,2] [] [] t32343 = true := by
  dsimp only [t32343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60957_ok,t60958_ok,t60959_ok,t60960_ok,t60961_ok]
  decide +kernel
def t32342 : CertTree := (.branch false t60952 [(2,t60953),(4,t60954),(5,t60955),(9,t60956)])
theorem t32342_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,8,7,6,0,2] [] [] t32342 = true := by
  dsimp only [t32342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60952_ok,t60953_ok,t60954_ok,t60955_ok,t60956_ok]
  decide +kernel
def t32341 : CertTree := (.branch false t60947 [(2,t60948),(4,t60949),(6,t60950),(9,t60951)])
theorem t32341_ok : checkTreeNode 12 85 9 [1,4,0,3,0,8,0,7,6,0,2] [] [] t32341 = true := by
  dsimp only [t32341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60947_ok,t60948_ok,t60949_ok,t60950_ok,t60951_ok]
  decide +kernel
def t32340 : CertTree := (.branch false t60942 [(2,t60943),(5,t60944),(6,t60945),(9,t60946)])
theorem t32340_ok : checkTreeNode 12 85 9 [1,4,0,3,8,0,0,7,6,0,2] [] [] t32340 = true := by
  dsimp only [t32340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60942_ok,t60943_ok,t60944_ok,t60945_ok,t60946_ok]
  decide +kernel
def t32339 : CertTree := (.conflictDup 0 3 7 9)
theorem t32339_ok : checkTreeNode 12 85 9 [1,4,8,3,0,0,0,7,6,0,2] [] [] t32339 = true := by
  decide +kernel
def t32338 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t32338_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,0,7,6,0,2] [8] [] t32338 = true := by
  decide +kernel
def t32337 : CertTree := (.branch false t60937 [(2,t60938),(4,t60939),(5,t60940),(7,t60941)])
theorem t32337_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,7,0,6,8,2] [] [] t32337 = true := by
  dsimp only [t32337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60937_ok,t60938_ok,t60939_ok,t60940_ok,t60941_ok]
  decide +kernel
def t32336 : CertTree := (.branch false t60932 [(2,t60933),(4,t60934),(5,t60935),(9,t60936)])
theorem t32336_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,7,8,6,0,2] [] [] t32336 = true := by
  dsimp only [t32336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60932_ok,t60933_ok,t60934_ok,t60935_ok,t60936_ok]
  decide +kernel
def t32335 : CertTree := (.branch false t60927 [(2,t60928),(4,t60929),(7,t60930),(9,t60931)])
theorem t32335_ok : checkTreeNode 12 85 9 [1,4,0,3,0,8,7,0,6,0,2] [] [] t32335 = true := by
  dsimp only [t32335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60927_ok,t60928_ok,t60929_ok,t60930_ok,t60931_ok]
  decide +kernel
def t32334 : CertTree := (.branch false t60922 [(2,t60923),(5,t60924),(7,t60925),(9,t60926)])
theorem t32334_ok : checkTreeNode 12 85 9 [1,4,0,3,8,0,7,0,6,0,2] [] [] t32334 = true := by
  dsimp only [t32334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60922_ok,t60923_ok,t60924_ok,t60925_ok,t60926_ok]
  decide +kernel
def t32333 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t32333_ok : checkTreeNode 12 85 9 [1,4,8,3,0,0,7,0,6,0,2] [] [] t32333 = true := by
  decide +kernel
def t32332 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t32332_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,7,0,6,0,2] [8] [] t32332 = true := by
  decide +kernel
def t32331 : CertTree := (.branch false t60917 [(2,t60918),(4,t60919),(6,t60920),(7,t60921)])
theorem t32331_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,0,0,6,8,2] [] [] t32331 = true := by
  dsimp only [t32331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60917_ok,t60918_ok,t60919_ok,t60920_ok,t60921_ok]
  decide +kernel
def t32330 : CertTree := (.branch false t60912 [(2,t60913),(4,t60914),(6,t60915),(9,t60916)])
theorem t32330_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,0,8,6,0,2] [] [] t32330 = true := by
  dsimp only [t32330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60912_ok,t60913_ok,t60914_ok,t60915_ok,t60916_ok]
  decide +kernel
def t32329 : CertTree := (.branch false t60907 [(2,t60908),(4,t60909),(7,t60910),(9,t60911)])
theorem t32329_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,8,0,6,0,2] [] [] t32329 = true := by
  dsimp only [t32329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60907_ok,t60908_ok,t60909_ok,t60910_ok,t60911_ok]
  decide +kernel
def t32328 : CertTree := (.branch false t60902 [(2,t60903),(6,t60904),(7,t60905),(9,t60906)])
theorem t32328_ok : checkTreeNode 12 85 9 [1,4,0,3,8,7,0,0,6,0,2] [] [] t32328 = true := by
  dsimp only [t32328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60902_ok,t60903_ok,t60904_ok,t60905_ok,t60906_ok]
  decide +kernel
def t32327 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t32327_ok : checkTreeNode 12 85 9 [1,4,8,3,0,7,0,0,6,0,2] [] [] t32327 = true := by
  decide +kernel
def t32326 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t32326_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,0,0,6,0,2] [8] [] t32326 = true := by
  decide +kernel
def t32325 : CertTree := (.conflictDup 3 5 9 11)
theorem t32325_ok : checkTreeNode 12 85 9 [1,4,0,3,7,0,0,0,6,8,2] [] [] t32325 = true := by
  decide +kernel
def t32324 : CertTree := (.branch false t60897 [(2,t60898),(5,t60899),(6,t60900),(9,t60901)])
theorem t32324_ok : checkTreeNode 12 85 9 [1,4,0,3,7,0,0,8,6,0,2] [] [] t32324 = true := by
  dsimp only [t32324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60897_ok,t60898_ok,t60899_ok,t60900_ok,t60901_ok]
  decide +kernel
def t32323 : CertTree := (.branch false t60892 [(2,t60893),(5,t60894),(7,t60895),(9,t60896)])
theorem t32323_ok : checkTreeNode 12 85 9 [1,4,0,3,7,0,8,0,6,0,2] [] [] t32323 = true := by
  dsimp only [t32323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60892_ok,t60893_ok,t60894_ok,t60895_ok,t60896_ok]
  decide +kernel
def t32322 : CertTree := (.branch false t60887 [(2,t60888),(6,t60889),(7,t60890),(9,t60891)])
theorem t32322_ok : checkTreeNode 12 85 9 [1,4,0,3,7,8,0,0,6,0,2] [] [] t32322 = true := by
  dsimp only [t32322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60887_ok,t60888_ok,t60889_ok,t60890_ok,t60891_ok]
  decide +kernel
def t32321 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t32321_ok : checkTreeNode 12 85 9 [1,4,8,3,7,0,0,0,6,0,2] [] [] t32321 = true := by
  decide +kernel
def t32320 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t32320_ok : checkTreeNode 12 85 9 [1,4,0,3,7,0,0,0,6,0,2] [8] [] t32320 = true := by
  decide +kernel
def t16179 : CertTree := (.branch false t32344 [(2,t32345),(4,t32346),(5,t32347),(6,t32348),(7,t32349)])
theorem t16179_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,0,0,6,7,2] [] [] t16179 = true := by
  dsimp only [t16179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32344_ok,t32345_ok,t32346_ok,t32347_ok,t32348_ok,t32349_ok]
  decide +kernel
def t16178 : CertTree := (.branch false t32338 [(2,t32339),(4,t32340),(5,t32341),(6,t32342),(9,t32343)])
theorem t16178_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,0,7,6,0,2] [] [] t16178 = true := by
  dsimp only [t16178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32338_ok,t32339_ok,t32340_ok,t32341_ok,t32342_ok,t32343_ok]
  decide +kernel
def t16177 : CertTree := (.branch false t32332 [(2,t32333),(4,t32334),(5,t32335),(7,t32336),(9,t32337)])
theorem t16177_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,7,0,6,0,2] [] [] t16177 = true := by
  dsimp only [t16177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32332_ok,t32333_ok,t32334_ok,t32335_ok,t32336_ok,t32337_ok]
  decide +kernel
def t16176 : CertTree := (.branch false t32326 [(2,t32327),(4,t32328),(6,t32329),(7,t32330),(9,t32331)])
theorem t16176_ok : checkTreeNode 12 85 8 [1,4,0,3,0,7,0,0,6,0,2] [] [] t16176 = true := by
  dsimp only [t16176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32326_ok,t32327_ok,t32328_ok,t32329_ok,t32330_ok,t32331_ok]
  decide +kernel
def t16175 : CertTree := (.branch false t32320 [(2,t32321),(5,t32322),(6,t32323),(7,t32324),(9,t32325)])
theorem t16175_ok : checkTreeNode 12 85 8 [1,4,0,3,7,0,0,0,6,0,2] [] [] t16175 = true := by
  dsimp only [t16175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32320_ok,t32321_ok,t32322_ok,t32323_ok,t32324_ok,t32325_ok]
  decide +kernel
def t16174 : CertTree := (.dual 10000 [(111,p 0x2e5a925d34cf1ca40c51862883142),(1111,p 0xb96a4974d13c62902946),(667,p 0x5cb5248a279a2948)] [])
theorem t16174_ok : checkTreeNode 12 85 8 [1,4,7,3,0,0,0,0,6,0,2] [] [] t16174 = true := by
  decide +kernel
def t16173 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t16173_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,0,0,6,0,2] [7] [] t16173 = true := by
  decide +kernel
def t7618 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t7618_ok : checkTreeNode 12 85 7 [1,4,0,0,3,0,0,0,0,0,2] [6] [] t7618 = true := by
  decide +kernel
def t7445 : CertTree := (.branch false t16173 [(2,t16174),(4,t16175),(5,t16176),(6,t16177),(7,t16178),(9,t16179)])
theorem t7445_ok : checkTreeNode 12 85 7 [1,4,0,3,0,0,0,0,6,0,2] [] [] t7445 = true := by
  dsimp only [t7445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16173_ok,t16174_ok,t16175_ok,t16176_ok,t16177_ok,t16178_ok,t16179_ok]
  decide +kernel
end Pure12L85
