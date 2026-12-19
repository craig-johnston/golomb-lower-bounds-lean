import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211095 : CertTree := (.conflictDup 4 6 8 10)
theorem t211095_ok : checkTreeNode 12 85 18 [2,1,12,7,11,10,6,8,17,4,5] [] [] t211095 = true := by
  decide +kernel
def t211094 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211094_ok : checkTreeNode 12 85 18 [2,1,12,7,11,10,6,8,0,4,5] [17] [] t211094 = true := by
  decide +kernel
def t210817 : CertTree := (.branch false t211094 [(8,t211095)])
theorem t210817_ok : checkTreeNode 12 85 17 [2,1,12,7,11,10,6,8,0,4,5] [] [] t210817 = true := by
  dsimp only [t210817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211094_ok,t211095_ok]
  decide +kernel
def t210816 : CertTree := (.conflictDup 1 4 7 10)
theorem t210816_ok : checkTreeNode 12 85 17 [2,1,16,10,8,6,7,12,11,4,5] [] [] t210816 = true := by
  decide +kernel
def t210815 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210815_ok : checkTreeNode 12 85 17 [2,1,0,10,8,6,7,12,11,4,5] [16] [] t210815 = true := by
  decide +kernel
def t209944 : CertTree := (.advance 5 7 t210817)
theorem t209944_ok : checkTreeNode 12 85 16 [2,1,12,7,11,10,6,8,0,4,5] [] [] t209944 = true := by
  dsimp only [t209944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210817_ok]
  decide +kernel
def t209943 : CertTree := (.branch false t210815 [(2,t210816)])
theorem t209943_ok : checkTreeNode 12 85 16 [2,1,0,10,8,6,7,12,11,4,5] [] [] t209943 = true := by
  dsimp only [t209943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210815_ok,t210816_ok]
  decide +kernel
def t207067 : CertTree := (.advance 0 3 t209944)
theorem t207067_ok : checkTreeNode 12 85 15 [2,1,12,7,11,10,6,8,0,4,5] [] [] t207067 = true := by
  dsimp only [t207067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209944_ok]
  decide +kernel
def t207066 : CertTree := (.conflictDup 3 5 6 8)
theorem t207066_ok : checkTreeNode 12 85 15 [2,1,0,11,10,6,7,14,8,4,5] [] [] t207066 = true := by
  decide +kernel
def t207065 : CertTree := (.conflictDup 0 3 8 11)
theorem t207065_ok : checkTreeNode 12 85 15 [2,1,14,11,10,6,7,0,8,4,5] [] [] t207065 = true := by
  decide +kernel
def t207064 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207064_ok : checkTreeNode 12 85 15 [2,1,0,11,10,6,7,0,8,4,5] [14] [] t207064 = true := by
  decide +kernel
def t207063 : CertTree := (.advance 8 10 t209943)
theorem t207063_ok : checkTreeNode 12 85 15 [2,1,0,10,8,6,7,12,11,4,5] [] [] t207063 = true := by
  dsimp only [t207063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209943_ok]
  decide +kernel
def t198701 : CertTree := (.conflictDup 4 6 7 9)
theorem t198701_ok : checkTreeNode 12 85 14 [2,1,0,7,11,10,6,13,8,4,5] [] [] t198701 = true := by
  decide +kernel
def t198700 : CertTree := (.conflictDup 0 3 5 7)
theorem t198700_ok : checkTreeNode 12 85 14 [2,1,13,7,11,10,6,0,8,4,5] [] [] t198700 = true := by
  decide +kernel
def t198699 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198699_ok : checkTreeNode 12 85 14 [2,1,0,7,11,10,6,0,8,4,5] [13] [] t198699 = true := by
  decide +kernel
def t198698 : CertTree := (.advance 6 8 t207067)
theorem t198698_ok : checkTreeNode 12 85 14 [2,1,12,7,11,10,6,8,0,4,5] [] [] t198698 = true := by
  dsimp only [t198698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207067_ok]
  decide +kernel
def t198697 : CertTree := (.conflictDup 3 6 6 9)
theorem t198697_ok : checkTreeNode 12 85 14 [2,1,0,10,12,6,8,13,7,4,5] [] [] t198697 = true := by
  decide +kernel
def t198696 : CertTree := (.conflictDup 0 3 8 11)
theorem t198696_ok : checkTreeNode 12 85 14 [2,1,13,10,12,6,8,0,7,4,5] [] [] t198696 = true := by
  decide +kernel
def t198695 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198695_ok : checkTreeNode 12 85 14 [2,1,0,10,12,6,8,0,7,4,5] [13] [] t198695 = true := by
  decide +kernel
def t198694 : CertTree := (.branch false t207064 [(2,t207065),(7,t207066)])
theorem t198694_ok : checkTreeNode 12 85 14 [2,1,0,11,10,6,7,0,8,4,5] [] [] t198694 = true := by
  dsimp only [t198694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207064_ok,t207065_ok,t207066_ok]
  decide +kernel
def t198693 : CertTree := (.advance 4 6 t207063)
theorem t198693_ok : checkTreeNode 12 85 14 [2,1,0,10,8,6,7,12,11,4,5] [] [] t198693 = true := by
  dsimp only [t198693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207063_ok]
  decide +kernel
def t179985 : CertTree := (.branch false t198699 [(2,t198700),(7,t198701)])
theorem t179985_ok : checkTreeNode 12 85 13 [2,1,0,7,11,10,6,0,8,4,5] [] [] t179985 = true := by
  dsimp only [t179985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198699_ok,t198700_ok,t198701_ok]
  decide +kernel
def t179984 : CertTree := (.conflictDup 4 6 8 11)
theorem t179984_ok : checkTreeNode 12 85 13 [2,1,0,7,11,10,6,8,12,4,5] [] [] t179984 = true := by
  decide +kernel
def t179983 : CertTree := (.advance 1 3 t198698)
theorem t179983_ok : checkTreeNode 12 85 13 [2,1,12,7,11,10,6,8,0,4,5] [] [] t179983 = true := by
  dsimp only [t179983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198698_ok]
  decide +kernel
def t179982 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179982_ok : checkTreeNode 12 85 13 [2,1,0,7,11,10,6,8,0,4,5] [12] [] t179982 = true := by
  decide +kernel
def t179981 : CertTree := (.conflictDup 4 6 8 11)
theorem t179981_ok : checkTreeNode 12 85 13 [2,1,0,7,12,8,6,10,11,4,5] [] [] t179981 = true := by
  decide +kernel
def t179980 : CertTree := (.conflictDup 1 4 8 11)
theorem t179980_ok : checkTreeNode 12 85 13 [2,1,12,7,0,8,6,10,11,4,5] [] [] t179980 = true := by
  decide +kernel
def t179979 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179979_ok : checkTreeNode 12 85 13 [2,1,0,7,0,8,6,10,11,4,5] [12] [] t179979 = true := by
  decide +kernel
def t179978 : CertTree := (.conflictDup 6 8 8 10)
theorem t179978_ok : checkTreeNode 12 85 13 [2,1,0,7,11,8,6,10,12,4,5] [] [] t179978 = true := by
  decide +kernel
def t179977 : CertTree := (.conflictDup 2 4 4 6)
theorem t179977_ok : checkTreeNode 12 85 13 [2,1,12,7,11,8,6,10,0,4,5] [] [] t179977 = true := by
  decide +kernel
def t179976 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179976_ok : checkTreeNode 12 85 13 [2,1,0,7,11,8,6,10,0,4,5] [12] [] t179976 = true := by
  decide +kernel
def t179975 : CertTree := (.conflictDup 4 6 6 8)
theorem t179975_ok : checkTreeNode 12 85 13 [2,1,0,7,10,8,6,12,11,4,5] [] [] t179975 = true := by
  decide +kernel
def t179974 : CertTree := (.conflictDup 1 4 8 11)
theorem t179974_ok : checkTreeNode 12 85 13 [2,1,12,7,10,8,6,0,11,4,5] [] [] t179974 = true := by
  decide +kernel
def t179973 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179973_ok : checkTreeNode 12 85 13 [2,1,0,7,10,8,6,0,11,4,5] [12] [] t179973 = true := by
  decide +kernel
def t179972 : CertTree := (.conflictDup 3 6 6 9)
theorem t179972_ok : checkTreeNode 12 85 13 [2,1,0,7,8,12,6,11,10,4,5] [] [] t179972 = true := by
  decide +kernel
def t179971 : CertTree := (.conflictDup 2 4 8 11)
theorem t179971_ok : checkTreeNode 12 85 13 [2,1,12,7,8,0,6,11,10,4,5] [] [] t179971 = true := by
  decide +kernel
def t179970 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179970_ok : checkTreeNode 12 85 13 [2,1,0,7,8,0,6,11,10,4,5] [12] [] t179970 = true := by
  decide +kernel
def t179969 : CertTree := (.conflictDup 6 8 8 10)
theorem t179969_ok : checkTreeNode 12 85 13 [2,1,0,7,8,11,6,10,12,4,5] [] [] t179969 = true := by
  decide +kernel
def t179968 : CertTree := (.conflictDup 2 5 5 8)
theorem t179968_ok : checkTreeNode 12 85 13 [2,1,12,7,8,11,6,10,0,4,5] [] [] t179968 = true := by
  decide +kernel
def t179967 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179967_ok : checkTreeNode 12 85 13 [2,1,0,7,8,11,6,10,0,4,5] [12] [] t179967 = true := by
  decide +kernel
def t179966 : CertTree := (.conflictDup 5 7 8 10)
theorem t179966_ok : checkTreeNode 12 85 13 [2,1,0,7,8,10,6,11,12,4,5] [] [] t179966 = true := by
  decide +kernel
def t179965 : CertTree := (.conflictDup 2 5 5 8)
theorem t179965_ok : checkTreeNode 12 85 13 [2,1,12,7,8,10,6,11,0,4,5] [] [] t179965 = true := by
  decide +kernel
def t179964 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179964_ok : checkTreeNode 12 85 13 [2,1,0,7,8,10,6,11,0,4,5] [12] [] t179964 = true := by
  decide +kernel
def t179963 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t179963_ok : checkTreeNode 12 85 13 [2,1,0,10,0,6,8,12,7,4,5] [] [] t179963 = true := by
  decide +kernel
def t179962 : CertTree := (.branch false t198695 [(2,t198696),(7,t198697)])
theorem t179962_ok : checkTreeNode 12 85 13 [2,1,0,10,12,6,8,0,7,4,5] [] [] t179962 = true := by
  dsimp only [t179962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198695_ok,t198696_ok,t198697_ok]
  decide +kernel
def t179961 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t179961_ok : checkTreeNode 12 85 13 [2,1,12,10,0,6,8,0,7,4,5] [] [] t179961 = true := by
  decide +kernel
def t179960 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t179960_ok : checkTreeNode 12 85 13 [2,1,0,10,0,6,8,0,7,4,5] [12] [] t179960 = true := by
  decide +kernel
def t179959 : CertTree := (.conflictDup 3 5 8 11)
theorem t179959_ok : checkTreeNode 12 85 13 [2,1,0,12,8,6,10,7,11,4,5] [] [] t179959 = true := by
  decide +kernel
def t179958 : CertTree := (.conflictDup 0 3 8 10)
theorem t179958_ok : checkTreeNode 12 85 13 [2,1,12,0,8,6,10,7,11,4,5] [] [] t179958 = true := by
  decide +kernel
def t179957 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t179957_ok : checkTreeNode 12 85 13 [2,1,0,0,8,6,10,7,11,4,5] [12] [] t179957 = true := by
  decide +kernel
def t179956 : CertTree := (.conflictDup 5 7 8 10)
theorem t179956_ok : checkTreeNode 12 85 13 [2,1,0,11,8,6,10,7,12,4,5] [] [] t179956 = true := by
  decide +kernel
def t179955 : CertTree := (.conflictDup 2 4 5 8)
theorem t179955_ok : checkTreeNode 12 85 13 [2,1,12,11,8,6,10,7,0,4,5] [] [] t179955 = true := by
  decide +kernel
def t179954 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179954_ok : checkTreeNode 12 85 13 [2,1,0,11,8,6,10,7,0,4,5] [12] [] t179954 = true := by
  decide +kernel
def t179953 : CertTree := (.conflictDup 3 5 8 11)
theorem t179953_ok : checkTreeNode 12 85 13 [2,1,0,8,12,6,10,7,11,4,5] [] [] t179953 = true := by
  decide +kernel
def t179952 : CertTree := (.conflictDup 2 4 8 11)
theorem t179952_ok : checkTreeNode 12 85 13 [2,1,12,8,0,6,10,7,11,4,5] [] [] t179952 = true := by
  decide +kernel
def t179951 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179951_ok : checkTreeNode 12 85 13 [2,1,0,8,0,6,10,7,11,4,5] [12] [] t179951 = true := by
  decide +kernel
def t179950 : CertTree := (.advance 5 7 t198694)
theorem t179950_ok : checkTreeNode 12 85 13 [2,1,0,11,10,6,7,0,8,4,5] [] [] t179950 = true := by
  dsimp only [t179950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198694_ok]
  decide +kernel
def t179949 : CertTree := (.conflictDup 4 7 8 11)
theorem t179949_ok : checkTreeNode 12 85 13 [2,1,0,11,8,6,7,10,12,4,5] [] [] t179949 = true := by
  decide +kernel
def t179948 : CertTree := (.conflictDup 2 4 5 8)
theorem t179948_ok : checkTreeNode 12 85 13 [2,1,12,11,8,6,7,10,0,4,5] [] [] t179948 = true := by
  decide +kernel
def t179947 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179947_ok : checkTreeNode 12 85 13 [2,1,0,11,8,6,7,10,0,4,5] [12] [] t179947 = true := by
  decide +kernel
def t179946 : CertTree := (.advance 5 7 t198693)
theorem t179946_ok : checkTreeNode 12 85 13 [2,1,0,10,8,6,7,12,11,4,5] [] [] t179946 = true := by
  dsimp only [t179946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198693_ok]
  decide +kernel
def t179945 : CertTree := (.conflictDup 0 3 8 10)
theorem t179945_ok : checkTreeNode 12 85 13 [2,1,12,10,8,6,7,0,11,4,5] [] [] t179945 = true := by
  decide +kernel
def t179944 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179944_ok : checkTreeNode 12 85 13 [2,1,0,10,8,6,7,0,11,4,5] [12] [] t179944 = true := by
  decide +kernel
def t179943 : CertTree := (.conflictDup 4 7 7 10)
theorem t179943_ok : checkTreeNode 12 85 13 [2,1,0,8,12,6,7,11,10,4,5] [] [] t179943 = true := by
  decide +kernel
def t179942 : CertTree := (.conflictDup 1 4 7 9)
theorem t179942_ok : checkTreeNode 12 85 13 [2,1,12,8,0,6,7,11,10,4,5] [] [] t179942 = true := by
  decide +kernel
def t179941 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179941_ok : checkTreeNode 12 85 13 [2,1,0,8,0,6,7,11,10,4,5] [12] [] t179941 = true := by
  decide +kernel
def t179940 : CertTree := (.conflictDup 3 5 8 11)
theorem t179940_ok : checkTreeNode 12 85 13 [2,1,0,8,12,6,7,10,11,4,5] [] [] t179940 = true := by
  decide +kernel
def t179939 : CertTree := (.conflictDup 2 4 8 11)
theorem t179939_ok : checkTreeNode 12 85 13 [2,1,12,8,0,6,7,10,11,4,5] [] [] t179939 = true := by
  decide +kernel
def t179938 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179938_ok : checkTreeNode 12 85 13 [2,1,0,8,0,6,7,10,11,4,5] [12] [] t179938 = true := by
  decide +kernel
def t179937 : CertTree := (.conflictDup 4 7 7 9)
theorem t179937_ok : checkTreeNode 12 85 13 [2,1,0,8,10,6,7,12,11,4,5] [] [] t179937 = true := by
  decide +kernel
def t179936 : CertTree := (.conflictDup 2 4 8 11)
theorem t179936_ok : checkTreeNode 12 85 13 [2,1,12,8,10,6,7,0,11,4,5] [] [] t179936 = true := by
  decide +kernel
def t179935 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179935_ok : checkTreeNode 12 85 13 [2,1,0,8,10,6,7,0,11,4,5] [12] [] t179935 = true := by
  decide +kernel
def t148121 : CertTree := (.conflictDup 6 8 8 11)
theorem t148121_ok : checkTreeNode 12 85 12 [2,1,0,7,0,10,6,11,8,4,5] [] [] t148121 = true := by
  decide +kernel
def t148120 : CertTree := (.advance 8 10 t179985)
theorem t148120_ok : checkTreeNode 12 85 12 [2,1,0,7,11,10,6,0,8,4,5] [] [] t148120 = true := by
  dsimp only [t148120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179985_ok]
  decide +kernel
def t148119 : CertTree := (.conflictDup 1 3 8 10)
theorem t148119_ok : checkTreeNode 12 85 12 [2,1,11,7,0,10,6,0,8,4,5] [] [] t148119 = true := by
  decide +kernel
def t148118 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t148118_ok : checkTreeNode 12 85 12 [2,1,0,7,0,10,6,0,8,4,5] [11] [] t148118 = true := by
  decide +kernel
def t148117 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t148117_ok : checkTreeNode 12 85 12 [2,1,0,7,0,10,6,8,11,4,5] [] [] t148117 = true := by
  decide +kernel
def t148116 : CertTree := (.branch false t179982 [(2,t179983),(8,t179984)])
theorem t148116_ok : checkTreeNode 12 85 12 [2,1,0,7,11,10,6,8,0,4,5] [] [] t148116 = true := by
  dsimp only [t148116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179982_ok,t179983_ok,t179984_ok]
  decide +kernel
def t148115 : CertTree := (.conflictDup 0 3 6 8)
theorem t148115_ok : checkTreeNode 12 85 12 [2,1,11,7,0,10,6,8,0,4,5] [] [] t148115 = true := by
  decide +kernel
def t148114 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148114_ok : checkTreeNode 12 85 12 [2,1,0,7,0,10,6,8,0,4,5] [11] [] t148114 = true := by
  decide +kernel
def t148113 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t148113_ok : checkTreeNode 12 85 12 [2,1,0,7,10,0,6,8,11,4,5] [] [] t148113 = true := by
  decide +kernel
def t148112 : CertTree := (.conflictDup 3 5 5 7)
theorem t148112_ok : checkTreeNode 12 85 12 [2,1,0,7,10,11,6,8,0,4,5] [] [] t148112 = true := by
  decide +kernel
def t148111 : CertTree := (.conflictDup 0 3 6 8)
theorem t148111_ok : checkTreeNode 12 85 12 [2,1,11,7,10,0,6,8,0,4,5] [] [] t148111 = true := by
  decide +kernel
def t148110 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148110_ok : checkTreeNode 12 85 12 [2,1,0,7,10,0,6,8,0,4,5] [11] [] t148110 = true := by
  decide +kernel
def t148109 : CertTree := (.branch false t179979 [(2,t179980),(4,t179981)])
theorem t148109_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,6,10,11,4,5] [] [] t148109 = true := by
  dsimp only [t148109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179979_ok,t179980_ok,t179981_ok]
  decide +kernel
def t148108 : CertTree := (.branch false t179976 [(2,t179977),(8,t179978)])
theorem t148108_ok : checkTreeNode 12 85 12 [2,1,0,7,11,8,6,10,0,4,5] [] [] t148108 = true := by
  dsimp only [t148108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179976_ok,t179977_ok,t179978_ok]
  decide +kernel
def t148107 : CertTree := (.conflictDup 0 3 5 7)
theorem t148107_ok : checkTreeNode 12 85 12 [2,1,11,7,0,8,6,10,0,4,5] [] [] t148107 = true := by
  decide +kernel
def t148106 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148106_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,6,10,0,4,5] [11] [] t148106 = true := by
  decide +kernel
def t148105 : CertTree := (.branch false t179973 [(2,t179974),(7,t179975)])
theorem t148105_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,6,0,11,4,5] [] [] t148105 = true := by
  dsimp only [t148105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179973_ok,t179974_ok,t179975_ok]
  decide +kernel
def t148104 : CertTree := (.conflictDup 3 5 6 8)
theorem t148104_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,6,11,0,4,5] [] [] t148104 = true := by
  decide +kernel
def t148103 : CertTree := (.conflictDup 0 3 5 7)
theorem t148103_ok : checkTreeNode 12 85 12 [2,1,11,7,10,8,6,0,0,4,5] [] [] t148103 = true := by
  decide +kernel
def t148102 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148102_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,6,0,0,4,5] [11] [] t148102 = true := by
  decide +kernel
def t148101 : CertTree := (.branch false t179970 [(2,t179971),(5,t179972)])
theorem t148101_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,6,11,10,4,5] [] [] t148101 = true := by
  dsimp only [t148101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179970_ok,t179971_ok,t179972_ok]
  decide +kernel
def t148100 : CertTree := (.conflictDup 4 6 8 11)
theorem t148100_ok : checkTreeNode 12 85 12 [2,1,0,7,8,11,6,0,10,4,5] [] [] t148100 = true := by
  decide +kernel
def t148099 : CertTree := (.conflictDup 1 4 8 11)
theorem t148099_ok : checkTreeNode 12 85 12 [2,1,11,7,8,0,6,0,10,4,5] [] [] t148099 = true := by
  decide +kernel
def t148098 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t148098_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,6,0,10,4,5] [11] [] t148098 = true := by
  decide +kernel
def t148097 : CertTree := (.conflictDup 3 5 8 10)
theorem t148097_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,6,10,11,4,5] [] [] t148097 = true := by
  decide +kernel
def t148096 : CertTree := (.branch false t179967 [(2,t179968),(8,t179969)])
theorem t148096_ok : checkTreeNode 12 85 12 [2,1,0,7,8,11,6,10,0,4,5] [] [] t148096 = true := by
  dsimp only [t148096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179967_ok,t179968_ok,t179969_ok]
  decide +kernel
def t148095 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t148095_ok : checkTreeNode 12 85 12 [2,1,11,7,8,0,6,10,0,4,5] [] [] t148095 = true := by
  decide +kernel
def t148094 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148094_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,6,10,0,4,5] [11] [] t148094 = true := by
  decide +kernel
def t148093 : CertTree := (.conflictDup 3 5 8 10)
theorem t148093_ok : checkTreeNode 12 85 12 [2,1,0,7,8,10,6,0,11,4,5] [] [] t148093 = true := by
  decide +kernel
def t148092 : CertTree := (.branch false t179964 [(2,t179965),(8,t179966)])
theorem t148092_ok : checkTreeNode 12 85 12 [2,1,0,7,8,10,6,11,0,4,5] [] [] t148092 = true := by
  dsimp only [t148092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179964_ok,t179965_ok,t179966_ok]
  decide +kernel
def t148091 : CertTree := (.conflictDup 2 4 4 6)
theorem t148091_ok : checkTreeNode 12 85 12 [2,1,11,7,8,10,6,0,0,4,5] [] [] t148091 = true := by
  decide +kernel
def t148090 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148090_ok : checkTreeNode 12 85 12 [2,1,0,7,8,10,6,0,0,4,5] [11] [] t148090 = true := by
  decide +kernel
def t148089 : CertTree := (.branch false t179960 [(2,t179961),(4,t179962),(7,t179963)])
theorem t148089_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,8,0,7,4,5] [] [] t148089 = true := by
  dsimp only [t148089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179960_ok,t179961_ok,t179962_ok,t179963_ok]
  decide +kernel
def t148088 : CertTree := (.conflictDup 6 8 8 10)
theorem t148088_ok : checkTreeNode 12 85 12 [2,1,0,0,10,6,8,7,11,4,5] [] [] t148088 = true := by
  decide +kernel
def t148087 : CertTree := (.conflictDup 3 5 5 8)
theorem t148087_ok : checkTreeNode 12 85 12 [2,1,0,11,10,6,8,7,0,4,5] [] [] t148087 = true := by
  decide +kernel
def t148086 : CertTree := (.conflictDup 0 3 5 7)
theorem t148086_ok : checkTreeNode 12 85 12 [2,1,11,0,10,6,8,7,0,4,5] [] [] t148086 = true := by
  decide +kernel
def t148085 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148085_ok : checkTreeNode 12 85 12 [2,1,0,0,10,6,8,7,0,4,5] [11] [] t148085 = true := by
  decide +kernel
def t148084 : CertTree := (.conflictDup 6 8 8 10)
theorem t148084_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,8,7,11,4,5] [] [] t148084 = true := by
  decide +kernel
def t148083 : CertTree := (.conflictDup 3 5 5 8)
theorem t148083_ok : checkTreeNode 12 85 12 [2,1,0,10,11,6,8,7,0,4,5] [] [] t148083 = true := by
  decide +kernel
def t148082 : CertTree := (.conflictDup 2 4 5 8)
theorem t148082_ok : checkTreeNode 12 85 12 [2,1,11,10,0,6,8,7,0,4,5] [] [] t148082 = true := by
  decide +kernel
def t148081 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148081_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,8,7,0,4,5] [11] [] t148081 = true := by
  decide +kernel
def t148080 : CertTree := (.branch false t179957 [(2,t179958),(3,t179959)])
theorem t148080_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,10,7,11,4,5] [] [] t148080 = true := by
  dsimp only [t148080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179957_ok,t179958_ok,t179959_ok]
  decide +kernel
def t148079 : CertTree := (.branch false t179954 [(2,t179955),(8,t179956)])
theorem t148079_ok : checkTreeNode 12 85 12 [2,1,0,11,8,6,10,7,0,4,5] [] [] t148079 = true := by
  dsimp only [t148079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179954_ok,t179955_ok,t179956_ok]
  decide +kernel
def t148078 : CertTree := (.conflictDup 0 3 4 6)
theorem t148078_ok : checkTreeNode 12 85 12 [2,1,11,0,8,6,10,7,0,4,5] [] [] t148078 = true := by
  decide +kernel
def t148077 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148077_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,10,7,0,4,5] [11] [] t148077 = true := by
  decide +kernel
def t148076 : CertTree := (.conflictDup 3 5 7 9)
theorem t148076_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,0,7,11,4,5] [] [] t148076 = true := by
  decide +kernel
def t148075 : CertTree := (.conflictDup 3 5 6 8)
theorem t148075_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,11,7,0,4,5] [] [] t148075 = true := by
  decide +kernel
def t148074 : CertTree := (.conflictDup 0 3 4 6)
theorem t148074_ok : checkTreeNode 12 85 12 [2,1,11,10,8,6,0,7,0,4,5] [] [] t148074 = true := by
  decide +kernel
def t148073 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148073_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,0,7,0,4,5] [11] [] t148073 = true := by
  decide +kernel
def t148072 : CertTree := (.conflictDup 5 7 7 9)
theorem t148072_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,11,7,10,4,5] [] [] t148072 = true := by
  decide +kernel
def t148071 : CertTree := (.conflictDup 3 5 8 11)
theorem t148071_ok : checkTreeNode 12 85 12 [2,1,0,8,11,6,0,7,10,4,5] [] [] t148071 = true := by
  decide +kernel
def t148070 : CertTree := (.conflictDup 2 4 8 11)
theorem t148070_ok : checkTreeNode 12 85 12 [2,1,11,8,0,6,0,7,10,4,5] [] [] t148070 = true := by
  decide +kernel
def t148069 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t148069_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,0,7,10,4,5] [11] [] t148069 = true := by
  decide +kernel
def t148068 : CertTree := (.branch false t179951 [(2,t179952),(4,t179953)])
theorem t148068_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,10,7,11,4,5] [] [] t148068 = true := by
  dsimp only [t148068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179951_ok,t179952_ok,t179953_ok]
  decide +kernel
def t148067 : CertTree := (.conflictDup 4 6 6 8)
theorem t148067_ok : checkTreeNode 12 85 12 [2,1,0,8,11,6,10,7,0,4,5] [] [] t148067 = true := by
  decide +kernel
def t148066 : CertTree := (.dual 4 [(1,p 0x1725281a3148)] [])
theorem t148066_ok : checkTreeNode 12 85 12 [2,1,11,8,0,6,10,7,0,4,5] [] [] t148066 = true := by
  decide +kernel
def t148065 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148065_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,10,7,0,4,5] [11] [] t148065 = true := by
  decide +kernel
def t148064 : CertTree := (.conflictDup 3 5 7 9)
theorem t148064_ok : checkTreeNode 12 85 12 [2,1,0,8,10,6,0,7,11,4,5] [] [] t148064 = true := by
  decide +kernel
def t148063 : CertTree := (.conflictDup 3 5 6 8)
theorem t148063_ok : checkTreeNode 12 85 12 [2,1,0,8,10,6,11,7,0,4,5] [] [] t148063 = true := by
  decide +kernel
def t148062 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t148062_ok : checkTreeNode 12 85 12 [2,1,11,8,10,6,0,7,0,4,5] [] [] t148062 = true := by
  decide +kernel
def t148061 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148061_ok : checkTreeNode 12 85 12 [2,1,0,8,10,6,0,7,0,4,5] [11] [] t148061 = true := by
  decide +kernel
def t148060 : CertTree := (.conflictDup 4 7 7 10)
theorem t148060_ok : checkTreeNode 12 85 12 [2,1,0,0,10,6,7,11,8,4,5] [] [] t148060 = true := by
  decide +kernel
def t148059 : CertTree := (.advance 8 10 t179950)
theorem t148059_ok : checkTreeNode 12 85 12 [2,1,0,11,10,6,7,0,8,4,5] [] [] t148059 = true := by
  dsimp only [t148059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179950_ok]
  decide +kernel
def t148058 : CertTree := (.conflictDup 1 3 8 10)
theorem t148058_ok : checkTreeNode 12 85 12 [2,1,11,0,10,6,7,0,8,4,5] [] [] t148058 = true := by
  decide +kernel
def t148057 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t148057_ok : checkTreeNode 12 85 12 [2,1,0,0,10,6,7,0,8,4,5] [11] [] t148057 = true := by
  decide +kernel
def t148056 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t148056_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,7,11,8,4,5] [] [] t148056 = true := by
  decide +kernel
def t148055 : CertTree := (.conflictDup 4 6 8 11)
theorem t148055_ok : checkTreeNode 12 85 12 [2,1,0,10,11,6,7,0,8,4,5] [] [] t148055 = true := by
  decide +kernel
def t148054 : CertTree := (.conflictDup 1 3 8 10)
theorem t148054_ok : checkTreeNode 12 85 12 [2,1,11,10,0,6,7,0,8,4,5] [] [] t148054 = true := by
  decide +kernel
def t148053 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t148053_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,7,0,8,4,5] [11] [] t148053 = true := by
  decide +kernel
def t148052 : CertTree := (.conflictDup 6 8 8 10)
theorem t148052_ok : checkTreeNode 12 85 12 [2,1,0,0,10,6,7,8,11,4,5] [] [] t148052 = true := by
  decide +kernel
def t148051 : CertTree := (.conflictDup 3 5 5 8)
theorem t148051_ok : checkTreeNode 12 85 12 [2,1,0,11,10,6,7,8,0,4,5] [] [] t148051 = true := by
  decide +kernel
def t148050 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t148050_ok : checkTreeNode 12 85 12 [2,1,11,0,10,6,7,8,0,4,5] [] [] t148050 = true := by
  decide +kernel
def t148049 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148049_ok : checkTreeNode 12 85 12 [2,1,0,0,10,6,7,8,0,4,5] [11] [] t148049 = true := by
  decide +kernel
def t148048 : CertTree := (.conflictDup 6 8 8 10)
theorem t148048_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,7,8,11,4,5] [] [] t148048 = true := by
  decide +kernel
def t148047 : CertTree := (.conflictDup 3 5 5 8)
theorem t148047_ok : checkTreeNode 12 85 12 [2,1,0,10,11,6,7,8,0,4,5] [] [] t148047 = true := by
  decide +kernel
def t148046 : CertTree := (.conflictDup 2 4 5 8)
theorem t148046_ok : checkTreeNode 12 85 12 [2,1,11,10,0,6,7,8,0,4,5] [] [] t148046 = true := by
  decide +kernel
def t148045 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148045_ok : checkTreeNode 12 85 12 [2,1,0,10,0,6,7,8,0,4,5] [11] [] t148045 = true := by
  decide +kernel
def t148044 : CertTree := (.conflictDup 4 7 7 9)
theorem t148044_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,7,10,11,4,5] [] [] t148044 = true := by
  decide +kernel
def t148043 : CertTree := (.branch false t179947 [(2,t179948),(8,t179949)])
theorem t148043_ok : checkTreeNode 12 85 12 [2,1,0,11,8,6,7,10,0,4,5] [] [] t148043 = true := by
  dsimp only [t148043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179947_ok,t179948_ok,t179949_ok]
  decide +kernel
def t148042 : CertTree := (.conflictDup 0 3 4 6)
theorem t148042_ok : checkTreeNode 12 85 12 [2,1,11,0,8,6,7,10,0,4,5] [] [] t148042 = true := by
  decide +kernel
def t148041 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148041_ok : checkTreeNode 12 85 12 [2,1,0,0,8,6,7,10,0,4,5] [11] [] t148041 = true := by
  decide +kernel
def t148040 : CertTree := (.branch false t179944 [(2,t179945),(7,t179946)])
theorem t148040_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,7,0,11,4,5] [] [] t148040 = true := by
  dsimp only [t148040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179944_ok,t179945_ok,t179946_ok]
  decide +kernel
def t148039 : CertTree := (.conflictDup 3 5 6 8)
theorem t148039_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,7,11,0,4,5] [] [] t148039 = true := by
  decide +kernel
def t148038 : CertTree := (.conflictDup 2 4 4 7)
theorem t148038_ok : checkTreeNode 12 85 12 [2,1,11,10,8,6,7,0,0,4,5] [] [] t148038 = true := by
  decide +kernel
def t148037 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148037_ok : checkTreeNode 12 85 12 [2,1,0,10,8,6,7,0,0,4,5] [11] [] t148037 = true := by
  decide +kernel
def t148036 : CertTree := (.branch false t179941 [(2,t179942),(4,t179943)])
theorem t148036_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,7,11,10,4,5] [] [] t148036 = true := by
  dsimp only [t148036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179941_ok,t179942_ok,t179943_ok]
  decide +kernel
def t148035 : CertTree := (.conflictDup 3 5 8 11)
theorem t148035_ok : checkTreeNode 12 85 12 [2,1,0,8,11,6,7,0,10,4,5] [] [] t148035 = true := by
  decide +kernel
def t148034 : CertTree := (.conflictDup 2 4 8 11)
theorem t148034_ok : checkTreeNode 12 85 12 [2,1,11,8,0,6,7,0,10,4,5] [] [] t148034 = true := by
  decide +kernel
def t148033 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t148033_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,7,0,10,4,5] [11] [] t148033 = true := by
  decide +kernel
def t148032 : CertTree := (.branch false t179938 [(2,t179939),(4,t179940)])
theorem t148032_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,7,10,11,4,5] [] [] t148032 = true := by
  dsimp only [t148032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179938_ok,t179939_ok,t179940_ok]
  decide +kernel
def t148031 : CertTree := (.conflictDup 4 6 6 8)
theorem t148031_ok : checkTreeNode 12 85 12 [2,1,0,8,11,6,7,10,0,4,5] [] [] t148031 = true := by
  decide +kernel
def t148030 : CertTree := (.dual 4 [(1,p 0x1725281a3148)] [])
theorem t148030_ok : checkTreeNode 12 85 12 [2,1,11,8,0,6,7,10,0,4,5] [] [] t148030 = true := by
  decide +kernel
def t148029 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148029_ok : checkTreeNode 12 85 12 [2,1,0,8,0,6,7,10,0,4,5] [11] [] t148029 = true := by
  decide +kernel
def t148028 : CertTree := (.branch false t179935 [(2,t179936),(7,t179937)])
theorem t148028_ok : checkTreeNode 12 85 12 [2,1,0,8,10,6,7,0,11,4,5] [] [] t148028 = true := by
  dsimp only [t148028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179935_ok,t179936_ok,t179937_ok]
  decide +kernel
def t148027 : CertTree := (.conflictDup 3 5 6 8)
theorem t148027_ok : checkTreeNode 12 85 12 [2,1,0,8,10,6,7,11,0,4,5] [] [] t148027 = true := by
  decide +kernel
def t148026 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t148026_ok : checkTreeNode 12 85 12 [2,1,11,8,10,6,7,0,0,4,5] [] [] t148026 = true := by
  decide +kernel
def t148025 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148025_ok : checkTreeNode 12 85 12 [2,1,0,8,10,6,7,0,0,4,5] [11] [] t148025 = true := by
  decide +kernel
def t108454 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t108454_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,6,10,8,4,5] [] [] t108454 = true := by
  decide +kernel
def t108453 : CertTree := (.branch false t148118 [(2,t148119),(4,t148120),(7,t148121)])
theorem t108453_ok : checkTreeNode 12 85 11 [2,1,0,7,0,10,6,0,8,4,5] [] [] t108453 = true := by
  dsimp only [t108453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148118_ok,t148119_ok,t148120_ok,t148121_ok]
  decide +kernel
def t108452 : CertTree := (.conflictDup 3 5 8 11)
theorem t108452_ok : checkTreeNode 12 85 11 [2,1,0,7,10,0,6,0,8,4,5] [] [] t108452 = true := by
  decide +kernel
def t108451 : CertTree := (.conflictDup 2 4 8 11)
theorem t108451_ok : checkTreeNode 12 85 11 [2,1,10,7,0,0,6,0,8,4,5] [] [] t108451 = true := by
  decide +kernel
def t108450 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t108450_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,6,0,8,4,5] [10] [] t108450 = true := by
  decide +kernel
def t108449 : CertTree := (.conflictDup 6 8 8 10)
theorem t108449_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,6,8,10,4,5] [] [] t108449 = true := by
  decide +kernel
def t108448 : CertTree := (.branch false t148114 [(2,t148115),(4,t148116),(8,t148117)])
theorem t108448_ok : checkTreeNode 12 85 11 [2,1,0,7,0,10,6,8,0,4,5] [] [] t108448 = true := by
  dsimp only [t108448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148114_ok,t148115_ok,t148116_ok,t148117_ok]
  decide +kernel
def t108447 : CertTree := (.branch false t148110 [(2,t148111),(5,t148112),(8,t148113)])
theorem t108447_ok : checkTreeNode 12 85 11 [2,1,0,7,10,0,6,8,0,4,5] [] [] t108447 = true := by
  dsimp only [t108447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148110_ok,t148111_ok,t148112_ok,t148113_ok]
  decide +kernel
def t108446 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t108446_ok : checkTreeNode 12 85 11 [2,1,10,7,0,0,6,8,0,4,5] [] [] t108446 = true := by
  decide +kernel
def t108445 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t108445_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,6,8,0,4,5] [10] [] t108445 = true := by
  decide +kernel
def t108444 : CertTree := (.conflictDup 5 7 8 10)
theorem t108444_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,6,0,10,4,5] [] [] t108444 = true := by
  decide +kernel
def t108443 : CertTree := (.branch false t148106 [(2,t148107),(4,t148108),(8,t148109)])
theorem t108443_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,6,10,0,4,5] [] [] t108443 = true := by
  dsimp only [t108443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148106_ok,t148107_ok,t148108_ok,t148109_ok]
  decide +kernel
def t108442 : CertTree := (.branch false t148102 [(2,t148103),(7,t148104),(8,t148105)])
theorem t108442_ok : checkTreeNode 12 85 11 [2,1,0,7,10,8,6,0,0,4,5] [] [] t108442 = true := by
  dsimp only [t108442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148102_ok,t148103_ok,t148104_ok,t148105_ok]
  decide +kernel
def t108441 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t108441_ok : checkTreeNode 12 85 11 [2,1,10,7,0,8,6,0,0,4,5] [] [] t108441 = true := by
  decide +kernel
def t108440 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108440_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,6,0,0,4,5] [10] [] t108440 = true := by
  decide +kernel
def t108439 : CertTree := (.branch false t148098 [(2,t148099),(5,t148100),(7,t148101)])
theorem t108439_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,6,0,10,4,5] [] [] t108439 = true := by
  dsimp only [t108439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148098_ok,t148099_ok,t148100_ok,t148101_ok]
  decide +kernel
def t108438 : CertTree := (.branch false t148094 [(2,t148095),(5,t148096),(8,t148097)])
theorem t108438_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,6,10,0,4,5] [] [] t108438 = true := by
  dsimp only [t108438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148094_ok,t148095_ok,t148096_ok,t148097_ok]
  decide +kernel
def t108437 : CertTree := (.branch false t148090 [(2,t148091),(7,t148092),(8,t148093)])
theorem t108437_ok : checkTreeNode 12 85 11 [2,1,0,7,8,10,6,0,0,4,5] [] [] t108437 = true := by
  dsimp only [t108437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148090_ok,t148091_ok,t148092_ok,t148093_ok]
  decide +kernel
def t108436 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t108436_ok : checkTreeNode 12 85 11 [2,1,10,7,8,0,6,0,0,4,5] [] [] t108436 = true := by
  decide +kernel
def t108435 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108435_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,6,0,0,4,5] [10] [] t108435 = true := by
  decide +kernel
def t108434 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t108434_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,8,10,7,4,5] [] [] t108434 = true := by
  decide +kernel
def t108433 : CertTree := (.conflictDup 4 6 8 11)
theorem t108433_ok : checkTreeNode 12 85 11 [2,1,0,0,10,6,8,0,7,4,5] [] [] t108433 = true := by
  decide +kernel
def t108432 : CertTree := (.advance 8 10 t148089)
theorem t108432_ok : checkTreeNode 12 85 11 [2,1,0,10,0,6,8,0,7,4,5] [] [] t108432 = true := by
  dsimp only [t108432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148089_ok]
  decide +kernel
def t108431 : CertTree := (.conflictDup 1 3 8 10)
theorem t108431_ok : checkTreeNode 12 85 11 [2,1,10,0,0,6,8,0,7,4,5] [] [] t108431 = true := by
  decide +kernel
def t108430 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t108430_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,8,0,7,4,5] [10] [] t108430 = true := by
  decide +kernel
def t108429 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t108429_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,0,10,7,4,5] [] [] t108429 = true := by
  decide +kernel
def t108428 : CertTree := (.conflictDup 5 7 8 11)
theorem t108428_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,10,0,7,4,5] [] [] t108428 = true := by
  decide +kernel
def t108427 : CertTree := (.conflictDup 4 6 8 11)
theorem t108427_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,0,0,7,4,5] [] [] t108427 = true := by
  decide +kernel
def t108426 : CertTree := (.conflictDup 1 3 8 10)
theorem t108426_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,0,0,7,4,5] [] [] t108426 = true := by
  decide +kernel
def t108425 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t108425_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,0,0,7,4,5] [10] [] t108425 = true := by
  decide +kernel
def t108424 : CertTree := (.conflictDup 5 7 8 10)
theorem t108424_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,8,7,10,4,5] [] [] t108424 = true := by
  decide +kernel
def t108423 : CertTree := (.branch false t148085 [(2,t148086),(3,t148087),(8,t148088)])
theorem t108423_ok : checkTreeNode 12 85 11 [2,1,0,0,10,6,8,7,0,4,5] [] [] t108423 = true := by
  dsimp only [t108423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148085_ok,t148086_ok,t148087_ok,t148088_ok]
  decide +kernel
def t108422 : CertTree := (.branch false t148081 [(2,t148082),(4,t148083),(8,t148084)])
theorem t108422_ok : checkTreeNode 12 85 11 [2,1,0,10,0,6,8,7,0,4,5] [] [] t108422 = true := by
  dsimp only [t108422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148081_ok,t148082_ok,t148083_ok,t148084_ok]
  decide +kernel
def t108421 : CertTree := (.dual 10000 [(909,p 0x2e5a5025271e58841842082102),(909,p 0x1725281a2108),(4546,p 0x162108)] [])
theorem t108421_ok : checkTreeNode 12 85 11 [2,1,10,0,0,6,8,7,0,4,5] [] [] t108421 = true := by
  decide +kernel
def t108420 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t108420_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,8,7,0,4,5] [10] [] t108420 = true := by
  decide +kernel
def t108419 : CertTree := (.conflictDup 4 6 8 10)
theorem t108419_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,0,7,10,4,5] [] [] t108419 = true := by
  decide +kernel
def t108418 : CertTree := (.branch false t148077 [(2,t148078),(3,t148079),(8,t148080)])
theorem t108418_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,10,7,0,4,5] [] [] t108418 = true := by
  dsimp only [t108418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148077_ok,t148078_ok,t148079_ok,t148080_ok]
  decide +kernel
def t108417 : CertTree := (.branch false t148073 [(2,t148074),(6,t148075),(8,t148076)])
theorem t108417_ok : checkTreeNode 12 85 11 [2,1,0,10,8,6,0,7,0,4,5] [] [] t108417 = true := by
  dsimp only [t108417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148073_ok,t148074_ok,t148075_ok,t148076_ok]
  decide +kernel
def t108416 : CertTree := (.dual 10000 [(3333,p 0x52523c73982108),(3334,p 0x12948739c2108),(3333,p 0x2108)] [])
theorem t108416_ok : checkTreeNode 12 85 11 [2,1,10,0,8,6,0,7,0,4,5] [] [] t108416 = true := by
  decide +kernel
def t108415 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108415_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,0,7,0,4,5] [10] [] t108415 = true := by
  decide +kernel
def t108414 : CertTree := (.branch false t148069 [(2,t148070),(4,t148071),(6,t148072)])
theorem t108414_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,0,7,10,4,5] [] [] t108414 = true := by
  dsimp only [t108414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148069_ok,t148070_ok,t148071_ok,t148072_ok]
  decide +kernel
def t108413 : CertTree := (.branch false t148065 [(2,t148066),(4,t148067),(8,t148068)])
theorem t108413_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,10,7,0,4,5] [] [] t108413 = true := by
  dsimp only [t108413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148065_ok,t148066_ok,t148067_ok,t148068_ok]
  decide +kernel
def t108412 : CertTree := (.branch false t148061 [(2,t148062),(6,t148063),(8,t148064)])
theorem t108412_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,0,7,0,4,5] [] [] t108412 = true := by
  dsimp only [t108412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148061_ok,t148062_ok,t148063_ok,t148064_ok]
  decide +kernel
def t108411 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t108411_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,0,7,0,4,5] [] [] t108411 = true := by
  decide +kernel
def t108410 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108410_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,0,7,0,4,5] [10] [] t108410 = true := by
  decide +kernel
def t108409 : CertTree := (.conflictDup 6 8 8 11)
theorem t108409_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,7,10,8,4,5] [] [] t108409 = true := by
  decide +kernel
def t108408 : CertTree := (.branch false t148057 [(2,t148058),(3,t148059),(7,t148060)])
theorem t108408_ok : checkTreeNode 12 85 11 [2,1,0,0,10,6,7,0,8,4,5] [] [] t108408 = true := by
  dsimp only [t108408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148057_ok,t148058_ok,t148059_ok,t148060_ok]
  decide +kernel
def t108407 : CertTree := (.branch false t148053 [(2,t148054),(4,t148055),(7,t148056)])
theorem t108407_ok : checkTreeNode 12 85 11 [2,1,0,10,0,6,7,0,8,4,5] [] [] t108407 = true := by
  dsimp only [t108407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148053_ok,t148054_ok,t148055_ok,t148056_ok]
  decide +kernel
def t108406 : CertTree := (.conflictDup 0 3 5 7)
theorem t108406_ok : checkTreeNode 12 85 11 [2,1,10,0,0,6,7,0,8,4,5] [] [] t108406 = true := by
  decide +kernel
def t108405 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t108405_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,7,0,8,4,5] [10] [] t108405 = true := by
  decide +kernel
def t108404 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t108404_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,7,8,10,4,5] [] [] t108404 = true := by
  decide +kernel
def t108403 : CertTree := (.branch false t148049 [(2,t148050),(3,t148051),(8,t148052)])
theorem t108403_ok : checkTreeNode 12 85 11 [2,1,0,0,10,6,7,8,0,4,5] [] [] t108403 = true := by
  dsimp only [t108403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148049_ok,t148050_ok,t148051_ok,t148052_ok]
  decide +kernel
def t108402 : CertTree := (.branch false t148045 [(2,t148046),(4,t148047),(8,t148048)])
theorem t108402_ok : checkTreeNode 12 85 11 [2,1,0,10,0,6,7,8,0,4,5] [] [] t108402 = true := by
  dsimp only [t108402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148045_ok,t148046_ok,t148047_ok,t148048_ok]
  decide +kernel
def t108401 : CertTree := (.conflictDup 0 3 5 7)
theorem t108401_ok : checkTreeNode 12 85 11 [2,1,10,0,0,6,7,8,0,4,5] [] [] t108401 = true := by
  decide +kernel
def t108400 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t108400_ok : checkTreeNode 12 85 11 [2,1,0,0,0,6,7,8,0,4,5] [10] [] t108400 = true := by
  decide +kernel
def t108399 : CertTree := (.conflictDup 4 6 8 10)
theorem t108399_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,7,0,10,4,5] [] [] t108399 = true := by
  decide +kernel
def t108398 : CertTree := (.branch false t148041 [(2,t148042),(3,t148043),(8,t148044)])
theorem t108398_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,7,10,0,4,5] [] [] t108398 = true := by
  dsimp only [t108398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148041_ok,t148042_ok,t148043_ok,t148044_ok]
  decide +kernel
def t108397 : CertTree := (.branch false t148037 [(2,t148038),(7,t148039),(8,t148040)])
theorem t108397_ok : checkTreeNode 12 85 11 [2,1,0,10,8,6,7,0,0,4,5] [] [] t108397 = true := by
  dsimp only [t108397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148037_ok,t148038_ok,t148039_ok,t148040_ok]
  decide +kernel
def t108396 : CertTree := (.conflictDup 0 3 5 7)
theorem t108396_ok : checkTreeNode 12 85 11 [2,1,10,0,8,6,7,0,0,4,5] [] [] t108396 = true := by
  decide +kernel
def t108395 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t108395_ok : checkTreeNode 12 85 11 [2,1,0,0,8,6,7,0,0,4,5] [10] [] t108395 = true := by
  decide +kernel
def t108394 : CertTree := (.branch false t148033 [(2,t148034),(4,t148035),(7,t148036)])
theorem t108394_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,7,0,10,4,5] [] [] t108394 = true := by
  dsimp only [t108394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148033_ok,t148034_ok,t148035_ok,t148036_ok]
  decide +kernel
def t108393 : CertTree := (.branch false t148029 [(2,t148030),(4,t148031),(8,t148032)])
theorem t108393_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,7,10,0,4,5] [] [] t108393 = true := by
  dsimp only [t108393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148029_ok,t148030_ok,t148031_ok,t148032_ok]
  decide +kernel
def t108392 : CertTree := (.branch false t148025 [(2,t148026),(7,t148027),(8,t148028)])
theorem t108392_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,7,0,0,4,5] [] [] t108392 = true := by
  dsimp only [t108392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148025_ok,t148026_ok,t148027_ok,t148028_ok]
  decide +kernel
def t108391 : CertTree := (.conflictDup 0 3 5 7)
theorem t108391_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,7,0,0,4,5] [] [] t108391 = true := by
  decide +kernel
def t108390 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108390_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,7,0,0,4,5] [10] [] t108390 = true := by
  decide +kernel
def t70494 : CertTree := (.branch false t108450 [(2,t108451),(4,t108452),(5,t108453),(7,t108454)])
theorem t70494_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,6,0,8,4,5] [] [] t70494 = true := by
  dsimp only [t70494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108450_ok,t108451_ok,t108452_ok,t108453_ok,t108454_ok]
  decide +kernel
def t70493 : CertTree := (.branch false t108445 [(2,t108446),(4,t108447),(5,t108448),(8,t108449)])
theorem t70493_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,6,8,0,4,5] [] [] t70493 = true := by
  dsimp only [t70493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108445_ok,t108446_ok,t108447_ok,t108448_ok,t108449_ok]
  decide +kernel
def t70492 : CertTree := (.branch false t108440 [(2,t108441),(4,t108442),(7,t108443),(8,t108444)])
theorem t70492_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,6,0,0,4,5] [] [] t70492 = true := by
  dsimp only [t70492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108440_ok,t108441_ok,t108442_ok,t108443_ok,t108444_ok]
  decide +kernel
def t70491 : CertTree := (.branch false t108435 [(2,t108436),(5,t108437),(7,t108438),(8,t108439)])
theorem t70491_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,6,0,0,4,5] [] [] t70491 = true := by
  dsimp only [t70491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108435_ok,t108436_ok,t108437_ok,t108438_ok,t108439_ok]
  decide +kernel
def t70490 : CertTree := (.branch false t108430 [(2,t108431),(3,t108432),(4,t108433),(7,t108434)])
theorem t70490_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,8,0,7,4,5] [] [] t70490 = true := by
  dsimp only [t70490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108430_ok,t108431_ok,t108432_ok,t108433_ok,t108434_ok]
  decide +kernel
def t70489 : CertTree := (.branch false t108425 [(2,t108426),(4,t108427),(6,t108428),(7,t108429)])
theorem t70489_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,0,0,7,4,5] [] [] t70489 = true := by
  dsimp only [t70489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108425_ok,t108426_ok,t108427_ok,t108428_ok,t108429_ok]
  decide +kernel
def t70488 : CertTree := (.branch false t108420 [(2,t108421),(3,t108422),(4,t108423),(8,t108424)])
theorem t70488_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,8,7,0,4,5] [] [] t70488 = true := by
  dsimp only [t70488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108420_ok,t108421_ok,t108422_ok,t108423_ok,t108424_ok]
  decide +kernel
def t70487 : CertTree := (.branch false t108415 [(2,t108416),(3,t108417),(6,t108418),(8,t108419)])
theorem t70487_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,7,0,4,5] [] [] t70487 = true := by
  dsimp only [t70487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108415_ok,t108416_ok,t108417_ok,t108418_ok,t108419_ok]
  decide +kernel
def t70486 : CertTree := (.branch false t108410 [(2,t108411),(4,t108412),(6,t108413),(8,t108414)])
theorem t70486_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,0,7,0,4,5] [] [] t70486 = true := by
  dsimp only [t70486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108410_ok,t108411_ok,t108412_ok,t108413_ok,t108414_ok]
  decide +kernel
def t70485 : CertTree := (.branch false t108405 [(2,t108406),(3,t108407),(4,t108408),(7,t108409)])
theorem t70485_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,7,0,8,4,5] [] [] t70485 = true := by
  dsimp only [t70485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108405_ok,t108406_ok,t108407_ok,t108408_ok,t108409_ok]
  decide +kernel
def t70484 : CertTree := (.branch false t108400 [(2,t108401),(3,t108402),(4,t108403),(8,t108404)])
theorem t70484_ok : checkTreeNode 12 85 10 [2,1,0,0,0,6,7,8,0,4,5] [] [] t70484 = true := by
  dsimp only [t70484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108400_ok,t108401_ok,t108402_ok,t108403_ok,t108404_ok]
  decide +kernel
def t70483 : CertTree := (.branch false t108395 [(2,t108396),(3,t108397),(7,t108398),(8,t108399)])
theorem t70483_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,7,0,0,4,5] [] [] t70483 = true := by
  dsimp only [t70483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108395_ok,t108396_ok,t108397_ok,t108398_ok,t108399_ok]
  decide +kernel
def t70482 : CertTree := (.branch false t108390 [(2,t108391),(4,t108392),(7,t108393),(8,t108394)])
theorem t70482_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,7,0,0,4,5] [] [] t70482 = true := by
  dsimp only [t70482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108390_ok,t108391_ok,t108392_ok,t108393_ok,t108394_ok]
  decide +kernel
def t37857 : CertTree := (.advance 9 11 t70494)
theorem t37857_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,0,8,4,5] [] [] t37857 = true := by
  dsimp only [t37857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70494_ok]
  decide +kernel
def t37856 : CertTree := (.advance 9 11 t70493)
theorem t37856_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,8,0,4,5] [] [] t37856 = true := by
  dsimp only [t37856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70493_ok]
  decide +kernel
def t37855 : CertTree := (.advance 9 11 t70492)
theorem t37855_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,6,0,0,4,5] [] [] t37855 = true := by
  dsimp only [t37855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70492_ok]
  decide +kernel
def t37854 : CertTree := (.advance 9 11 t70491)
theorem t37854_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,6,0,0,4,5] [] [] t37854 = true := by
  dsimp only [t37854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70491_ok]
  decide +kernel
def t37853 : CertTree := (.conflictDup 1 3 9 11)
theorem t37853_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,6,0,0,4,5] [] [] t37853 = true := by
  decide +kernel
def t37852 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t37852_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,6,0,0,4,5] [8] [] t37852 = true := by
  decide +kernel
def t37851 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t37851_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,8,7,4,5] [] [] t37851 = true := by
  decide +kernel
def t37850 : CertTree := (.advance 9 11 t70490)
theorem t37850_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,8,0,7,4,5] [] [] t37850 = true := by
  dsimp only [t37850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70490_ok]
  decide +kernel
def t37849 : CertTree := (.dual 10000 [(1111,p 0x2a88e730d1c318818c2),(1111,p 0x2678e730b1c318818c2),(1111,p 0x2278e730b1c318818c2),(2223,p 0x44739c2108)] [])
theorem t37849_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,0,0,7,4,5] [] [] t37849 = true := by
  decide +kernel
def t37848 : CertTree := (.advance 9 11 t70489)
theorem t37848_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,0,0,7,4,5] [] [] t37848 = true := by
  dsimp only [t37848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70489_ok]
  decide +kernel
def t37847 : CertTree := (.conflictDup 1 3 9 11)
theorem t37847_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,0,0,7,4,5] [] [] t37847 = true := by
  decide +kernel
def t37846 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t37846_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,0,7,4,5] [8] [] t37846 = true := by
  decide +kernel
def t37845 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t37845_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,7,8,4,5] [] [] t37845 = true := by
  decide +kernel
def t37844 : CertTree := (.advance 9 11 t70488)
theorem t37844_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,8,7,0,4,5] [] [] t37844 = true := by
  dsimp only [t37844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70488_ok]
  decide +kernel
def t37843 : CertTree := (.advance 9 11 t70487)
theorem t37843_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,0,7,0,4,5] [] [] t37843 = true := by
  dsimp only [t37843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70487_ok]
  decide +kernel
def t37842 : CertTree := (.advance 9 11 t70486)
theorem t37842_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,0,7,0,4,5] [] [] t37842 = true := by
  dsimp only [t37842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70486_ok]
  decide +kernel
def t37841 : CertTree := (.conflictDup 1 3 9 11)
theorem t37841_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,0,7,0,4,5] [] [] t37841 = true := by
  decide +kernel
def t37840 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37840_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,7,0,4,5] [8] [] t37840 = true := by
  decide +kernel
def t37839 : CertTree := (.advance 9 11 t70485)
theorem t37839_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,0,8,4,5] [] [] t37839 = true := by
  dsimp only [t37839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70485_ok]
  decide +kernel
def t37838 : CertTree := (.advance 9 11 t70484)
theorem t37838_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,8,0,4,5] [] [] t37838 = true := by
  dsimp only [t37838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70484_ok]
  decide +kernel
def t37837 : CertTree := (.advance 9 11 t70483)
theorem t37837_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,7,0,0,4,5] [] [] t37837 = true := by
  dsimp only [t37837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70483_ok]
  decide +kernel
def t37836 : CertTree := (.advance 9 11 t70482)
theorem t37836_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,7,0,0,4,5] [] [] t37836 = true := by
  dsimp only [t37836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70482_ok]
  decide +kernel
def t37835 : CertTree := (.conflictDup 1 3 9 11)
theorem t37835_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,7,0,0,4,5] [] [] t37835 = true := by
  decide +kernel
def t37834 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t37834_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,7,0,0,4,5] [8] [] t37834 = true := by
  decide +kernel
def t19024 : CertTree := (.branch false t37852 [(2,t37853),(4,t37854),(5,t37855),(7,t37856),(8,t37857)])
theorem t19024_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,6,0,0,4,5] [] [] t19024 = true := by
  dsimp only [t19024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37852_ok,t37853_ok,t37854_ok,t37855_ok,t37856_ok,t37857_ok]
  decide +kernel
def t19023 : CertTree := (.dual 1 [(1,p 0x4c84206962108)] [])
theorem t19023_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,6,0,0,4,5] [] [] t19023 = true := by
  decide +kernel
def t19022 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t19022_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,0,0,4,5] [7] [] t19022 = true := by
  decide +kernel
def t19021 : CertTree := (.branch false t37846 [(2,t37847),(3,t37848),(4,t37849),(6,t37850),(7,t37851)])
theorem t19021_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,0,7,4,5] [] [] t19021 = true := by
  dsimp only [t19021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37846_ok,t37847_ok,t37848_ok,t37849_ok,t37850_ok,t37851_ok]
  decide +kernel
def t19020 : CertTree := (.branch false t37840 [(2,t37841),(3,t37842),(4,t37843),(6,t37844),(8,t37845)])
theorem t19020_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,7,0,4,5] [] [] t19020 = true := by
  dsimp only [t19020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37840_ok,t37841_ok,t37842_ok,t37843_ok,t37844_ok,t37845_ok]
  decide +kernel
def t19019 : CertTree := (.branch false t37834 [(2,t37835),(3,t37836),(4,t37837),(7,t37838),(8,t37839)])
theorem t19019_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,7,0,0,4,5] [] [] t19019 = true := by
  dsimp only [t19019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37834_ok,t37835_ok,t37836_ok,t37837_ok,t37838_ok,t37839_ok]
  decide +kernel
end Pure12L85
