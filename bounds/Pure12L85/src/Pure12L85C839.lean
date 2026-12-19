import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210672 : CertTree := (.conflictDup 5 8 8 11)
theorem t210672_ok : checkTreeNode 12 85 17 [1,7,11,15,5,9,3,10,16,4,2] [] [] t210672 = true := by
  decide +kernel
def t210671 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210671_ok : checkTreeNode 12 85 17 [1,7,11,15,5,9,3,10,0,4,2] [16] [] t210671 = true := by
  decide +kernel
def t210670 : CertTree := (.conflictDup 2 4 8 11)
theorem t210670_ok : checkTreeNode 12 85 17 [1,8,16,5,7,10,3,11,15,4,2] [] [] t210670 = true := by
  decide +kernel
def t210669 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210669_ok : checkTreeNode 12 85 17 [1,8,0,5,7,10,3,11,15,4,2] [16] [] t210669 = true := by
  decide +kernel
def t209573 : CertTree := (.conflictDup 0 3 8 10)
theorem t209573_ok : checkTreeNode 12 85 16 [1,7,11,0,5,9,3,10,15,4,2] [] [] t209573 = true := by
  decide +kernel
def t209572 : CertTree := (.branch false t210671 [(8,t210672)])
theorem t209572_ok : checkTreeNode 12 85 16 [1,7,11,15,5,9,3,10,0,4,2] [] [] t209572 = true := by
  dsimp only [t209572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210671_ok,t210672_ok]
  decide +kernel
def t209571 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209571_ok : checkTreeNode 12 85 16 [1,7,11,0,5,9,3,10,0,4,2] [15] [] t209571 = true := by
  decide +kernel
def t209570 : CertTree := (.conflictDup 4 7 8 11)
theorem t209570_ok : checkTreeNode 12 85 16 [1,8,0,5,7,11,3,10,15,4,2] [] [] t209570 = true := by
  decide +kernel
def t209569 : CertTree := (.conflictDup 0 3 5 8)
theorem t209569_ok : checkTreeNode 12 85 16 [1,8,15,5,7,11,3,10,0,4,2] [] [] t209569 = true := by
  decide +kernel
def t209568 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209568_ok : checkTreeNode 12 85 16 [1,8,0,5,7,11,3,10,0,4,2] [15] [] t209568 = true := by
  decide +kernel
def t209567 : CertTree := (.branch false t210669 [(2,t210670)])
theorem t209567_ok : checkTreeNode 12 85 16 [1,8,0,5,7,10,3,11,15,4,2] [] [] t209567 = true := by
  dsimp only [t209567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210669_ok,t210670_ok]
  decide +kernel
def t209566 : CertTree := (.conflictDup 0 3 5 8)
theorem t209566_ok : checkTreeNode 12 85 16 [1,8,15,5,7,10,3,11,0,4,2] [] [] t209566 = true := by
  decide +kernel
def t209565 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209565_ok : checkTreeNode 12 85 16 [1,8,0,5,7,10,3,11,0,4,2] [15] [] t209565 = true := by
  decide +kernel
def t205842 : CertTree := (.conflictDup 4 7 8 10)
theorem t205842_ok : checkTreeNode 12 85 15 [1,7,0,11,5,10,3,9,14,4,2] [] [] t205842 = true := by
  decide +kernel
def t205841 : CertTree := (.conflictDup 0 3 5 8)
theorem t205841_ok : checkTreeNode 12 85 15 [1,7,14,11,5,10,3,9,0,4,2] [] [] t205841 = true := by
  decide +kernel
def t205840 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205840_ok : checkTreeNode 12 85 15 [1,7,0,11,5,10,3,9,0,4,2] [14] [] t205840 = true := by
  decide +kernel
def t205839 : CertTree := (.branch false t209571 [(3,t209572),(8,t209573)])
theorem t205839_ok : checkTreeNode 12 85 15 [1,7,11,0,5,9,3,10,0,4,2] [] [] t205839 = true := by
  dsimp only [t205839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209571_ok,t209572_ok,t209573_ok]
  decide +kernel
def t205838 : CertTree := (.conflictDup 2 5 7 11)
theorem t205838_ok : checkTreeNode 12 85 15 [1,8,12,5,10,0,3,14,7,4,2] [] [] t205838 = true := by
  decide +kernel
def t205837 : CertTree := (.conflictDup 2 4 5 7)
theorem t205837_ok : checkTreeNode 12 85 15 [1,8,12,5,10,14,3,0,7,4,2] [] [] t205837 = true := by
  decide +kernel
def t205836 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205836_ok : checkTreeNode 12 85 15 [1,8,12,5,10,0,3,0,7,4,2] [14] [] t205836 = true := by
  decide +kernel
def t205835 : CertTree := (.conflictDup 2 4 8 11)
theorem t205835_ok : checkTreeNode 12 85 15 [1,8,14,5,11,7,3,12,13,4,2] [] [] t205835 = true := by
  decide +kernel
def t205834 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t205834_ok : checkTreeNode 12 85 15 [1,8,0,5,11,7,3,12,13,4,2] [14] [] t205834 = true := by
  decide +kernel
def t205833 : CertTree := (.conflictDup 3 6 8 11)
theorem t205833_ok : checkTreeNode 12 85 15 [1,9,0,5,7,8,3,13,14,4,2] [] [] t205833 = true := by
  decide +kernel
def t205832 : CertTree := (.conflictDup 0 3 5 8)
theorem t205832_ok : checkTreeNode 12 85 15 [1,9,14,5,7,8,3,13,0,4,2] [] [] t205832 = true := by
  decide +kernel
def t205831 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205831_ok : checkTreeNode 12 85 15 [1,9,0,5,7,8,3,13,0,4,2] [14] [] t205831 = true := by
  decide +kernel
def t205830 : CertTree := (.conflictDup 5 7 8 11)
theorem t205830_ok : checkTreeNode 12 85 15 [1,8,0,5,7,14,3,10,11,4,2] [] [] t205830 = true := by
  decide +kernel
def t205829 : CertTree := (.conflictDup 1 4 7 11)
theorem t205829_ok : checkTreeNode 12 85 15 [1,8,14,5,7,0,3,10,11,4,2] [] [] t205829 = true := by
  decide +kernel
def t205828 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205828_ok : checkTreeNode 12 85 15 [1,8,0,5,7,0,3,10,11,4,2] [14] [] t205828 = true := by
  decide +kernel
def t205827 : CertTree := (.branch false t209568 [(2,t209569),(8,t209570)])
theorem t205827_ok : checkTreeNode 12 85 15 [1,8,0,5,7,11,3,10,0,4,2] [] [] t205827 = true := by
  dsimp only [t205827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209568_ok,t209569_ok,t209570_ok]
  decide +kernel
def t205826 : CertTree := (.conflictDup 0 3 8 11)
theorem t205826_ok : checkTreeNode 12 85 15 [1,8,11,5,7,0,3,10,14,4,2] [] [] t205826 = true := by
  decide +kernel
def t205825 : CertTree := (.conflictDup 1 4 4 7)
theorem t205825_ok : checkTreeNode 12 85 15 [1,8,11,5,7,14,3,10,0,4,2] [] [] t205825 = true := by
  decide +kernel
def t205824 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205824_ok : checkTreeNode 12 85 15 [1,8,11,5,7,0,3,10,0,4,2] [14] [] t205824 = true := by
  decide +kernel
def t205823 : CertTree := (.branch false t209565 [(2,t209566),(8,t209567)])
theorem t205823_ok : checkTreeNode 12 85 15 [1,8,0,5,7,10,3,11,0,4,2] [] [] t205823 = true := by
  dsimp only [t205823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209565_ok,t209566_ok,t209567_ok]
  decide +kernel
def t195980 : CertTree := (.branch false t205840 [(2,t205841),(8,t205842)])
theorem t195980_ok : checkTreeNode 12 85 14 [1,7,0,11,5,10,3,9,0,4,2] [] [] t195980 = true := by
  dsimp only [t195980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205840_ok,t205841_ok,t205842_ok]
  decide +kernel
def t195979 : CertTree := (.conflictDup 4 7 8 11)
theorem t195979_ok : checkTreeNode 12 85 14 [1,7,0,10,5,11,3,9,13,4,2] [] [] t195979 = true := by
  decide +kernel
def t195978 : CertTree := (.conflictDup 2 4 5 8)
theorem t195978_ok : checkTreeNode 12 85 14 [1,7,13,10,5,11,3,9,0,4,2] [] [] t195978 = true := by
  decide +kernel
def t195977 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195977_ok : checkTreeNode 12 85 14 [1,7,0,10,5,11,3,9,0,4,2] [13] [] t195977 = true := by
  decide +kernel
def t195976 : CertTree := (.conflictDup 0 3 8 11)
theorem t195976_ok : checkTreeNode 12 85 14 [1,7,11,10,5,0,3,9,13,4,2] [] [] t195976 = true := by
  decide +kernel
def t195975 : CertTree := (.conflictDup 2 4 4 7)
theorem t195975_ok : checkTreeNode 12 85 14 [1,7,11,10,5,13,3,9,0,4,2] [] [] t195975 = true := by
  decide +kernel
def t195974 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195974_ok : checkTreeNode 12 85 14 [1,7,11,10,5,0,3,9,0,4,2] [13] [] t195974 = true := by
  decide +kernel
def t195973 : CertTree := (.conflictDup 4 7 8 11)
theorem t195973_ok : checkTreeNode 12 85 14 [1,7,10,0,5,11,3,9,13,4,2] [] [] t195973 = true := by
  decide +kernel
def t195972 : CertTree := (.conflictDup 2 4 5 8)
theorem t195972_ok : checkTreeNode 12 85 14 [1,7,10,13,5,11,3,9,0,4,2] [] [] t195972 = true := by
  decide +kernel
def t195971 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t195971_ok : checkTreeNode 12 85 14 [1,7,10,0,5,11,3,9,0,4,2] [13] [] t195971 = true := by
  decide +kernel
def t195970 : CertTree := (.conflictDup 1 3 8 10)
theorem t195970_ok : checkTreeNode 12 85 14 [1,7,10,11,5,0,3,9,13,4,2] [] [] t195970 = true := by
  decide +kernel
def t195969 : CertTree := (.conflictDup 3 5 5 7)
theorem t195969_ok : checkTreeNode 12 85 14 [1,7,10,11,5,13,3,9,0,4,2] [] [] t195969 = true := by
  decide +kernel
def t195968 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195968_ok : checkTreeNode 12 85 14 [1,7,10,11,5,0,3,9,0,4,2] [13] [] t195968 = true := by
  decide +kernel
def t195967 : CertTree := (.advance 4 6 t205839)
theorem t195967_ok : checkTreeNode 12 85 14 [1,7,11,0,5,9,3,10,0,4,2] [] [] t195967 = true := by
  dsimp only [t195967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205839_ok]
  decide +kernel
def t195966 : CertTree := (.conflictDup 0 3 8 11)
theorem t195966_ok : checkTreeNode 12 85 14 [1,7,11,10,5,9,3,0,13,4,2] [] [] t195966 = true := by
  decide +kernel
def t195965 : CertTree := (.dual 10000 [(10000,p 0x4a52)] [])
theorem t195965_ok : checkTreeNode 12 85 14 [1,7,11,10,5,9,3,13,0,4,2] [] [] t195965 = true := by
  decide +kernel
def t195964 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t195964_ok : checkTreeNode 12 85 14 [1,7,11,10,5,9,3,0,0,4,2] [13] [] t195964 = true := by
  decide +kernel
def t195963 : CertTree := (.branch false t205836 [(5,t205837),(7,t205838)])
theorem t195963_ok : checkTreeNode 12 85 14 [1,8,12,5,10,0,3,0,7,4,2] [] [] t195963 = true := by
  dsimp only [t195963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205836_ok,t205837_ok,t205838_ok]
  decide +kernel
def t195962 : CertTree := (.conflictDup 3 5 8 10)
theorem t195962_ok : checkTreeNode 12 85 14 [1,8,0,5,12,11,3,7,13,4,2] [] [] t195962 = true := by
  decide +kernel
def t195961 : CertTree := (.conflictDup 1 3 5 8)
theorem t195961_ok : checkTreeNode 12 85 14 [1,8,13,5,12,11,3,7,0,4,2] [] [] t195961 = true := by
  decide +kernel
def t195960 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195960_ok : checkTreeNode 12 85 14 [1,8,0,5,12,11,3,7,0,4,2] [13] [] t195960 = true := by
  decide +kernel
def t195959 : CertTree := (.conflictDup 4 7 7 11)
theorem t195959_ok : checkTreeNode 12 85 14 [1,8,0,5,11,12,3,7,13,4,2] [] [] t195959 = true := by
  decide +kernel
def t195958 : CertTree := (.conflictDup 0 3 5 8)
theorem t195958_ok : checkTreeNode 12 85 14 [1,8,13,5,11,12,3,7,0,4,2] [] [] t195958 = true := by
  decide +kernel
def t195957 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195957_ok : checkTreeNode 12 85 14 [1,8,0,5,11,12,3,7,0,4,2] [13] [] t195957 = true := by
  decide +kernel
def t195956 : CertTree := (.conflictDup 2 4 8 10)
theorem t195956_ok : checkTreeNode 12 85 14 [1,8,12,5,11,0,3,7,13,4,2] [] [] t195956 = true := by
  decide +kernel
def t195955 : CertTree := (.conflictDup 3 5 5 7)
theorem t195955_ok : checkTreeNode 12 85 14 [1,8,12,5,11,13,3,7,0,4,2] [] [] t195955 = true := by
  decide +kernel
def t195954 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195954_ok : checkTreeNode 12 85 14 [1,8,12,5,11,0,3,7,0,4,2] [13] [] t195954 = true := by
  decide +kernel
def t195953 : CertTree := (.conflictDup 1 3 8 11)
theorem t195953_ok : checkTreeNode 12 85 14 [1,8,11,5,0,12,3,7,13,4,2] [] [] t195953 = true := by
  decide +kernel
def t195952 : CertTree := (.conflictDup 0 4 4 6)
theorem t195952_ok : checkTreeNode 12 85 14 [1,8,11,5,13,12,3,7,0,4,2] [] [] t195952 = true := by
  decide +kernel
def t195951 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195951_ok : checkTreeNode 12 85 14 [1,8,11,5,0,12,3,7,0,4,2] [13] [] t195951 = true := by
  decide +kernel
def t195950 : CertTree := (.conflictDup 1 3 8 11)
theorem t195950_ok : checkTreeNode 12 85 14 [1,8,11,5,12,0,3,7,13,4,2] [] [] t195950 = true := by
  decide +kernel
def t195949 : CertTree := (.conflictDup 2 4 5 7)
theorem t195949_ok : checkTreeNode 12 85 14 [1,8,11,5,12,13,3,7,0,4,2] [] [] t195949 = true := by
  decide +kernel
def t195948 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195948_ok : checkTreeNode 12 85 14 [1,8,11,5,12,0,3,7,0,4,2] [13] [] t195948 = true := by
  decide +kernel
def t195947 : CertTree := (.conflictDup 3 5 8 11)
theorem t195947_ok : checkTreeNode 12 85 14 [1,8,0,5,13,7,3,11,12,4,2] [] [] t195947 = true := by
  decide +kernel
def t195946 : CertTree := (.conflictDup 2 4 8 11)
theorem t195946_ok : checkTreeNode 12 85 14 [1,8,13,5,0,7,3,11,12,4,2] [] [] t195946 = true := by
  decide +kernel
def t195945 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195945_ok : checkTreeNode 12 85 14 [1,8,0,5,0,7,3,11,12,4,2] [13] [] t195945 = true := by
  decide +kernel
def t195944 : CertTree := (.conflictDup 4 6 8 11)
theorem t195944_ok : checkTreeNode 12 85 14 [1,8,0,5,12,7,3,11,13,4,2] [] [] t195944 = true := by
  decide +kernel
def t195943 : CertTree := (.conflictDup 1 3 5 8)
theorem t195943_ok : checkTreeNode 12 85 14 [1,8,13,5,12,7,3,11,0,4,2] [] [] t195943 = true := by
  decide +kernel
def t195942 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195942_ok : checkTreeNode 12 85 14 [1,8,0,5,12,7,3,11,0,4,2] [13] [] t195942 = true := by
  decide +kernel
def t195941 : CertTree := (.branch false t205834 [(2,t205835)])
theorem t195941_ok : checkTreeNode 12 85 14 [1,8,0,5,11,7,3,12,13,4,2] [] [] t195941 = true := by
  dsimp only [t195941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205834_ok,t205835_ok]
  decide +kernel
def t195940 : CertTree := (.conflictDup 0 3 5 8)
theorem t195940_ok : checkTreeNode 12 85 14 [1,8,13,5,11,7,3,12,0,4,2] [] [] t195940 = true := by
  decide +kernel
def t195939 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195939_ok : checkTreeNode 12 85 14 [1,8,0,5,11,7,3,12,0,4,2] [13] [] t195939 = true := by
  decide +kernel
def t195938 : CertTree := (.conflictDup 1 3 8 11)
theorem t195938_ok : checkTreeNode 12 85 14 [1,8,11,5,0,7,3,12,13,4,2] [] [] t195938 = true := by
  decide +kernel
def t195937 : CertTree := (.conflictDup 0 3 4 6)
theorem t195937_ok : checkTreeNode 12 85 14 [1,8,11,5,13,7,3,12,0,4,2] [] [] t195937 = true := by
  decide +kernel
def t195936 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195936_ok : checkTreeNode 12 85 14 [1,8,11,5,0,7,3,12,0,4,2] [13] [] t195936 = true := by
  decide +kernel
def t195935 : CertTree := (.dual 2 [(1,p 0x44841c20c6)] [])
theorem t195935_ok : checkTreeNode 12 85 14 [1,9,0,5,7,8,3,0,13,4,2] [] [] t195935 = true := by
  decide +kernel
def t195934 : CertTree := (.branch false t205831 [(2,t205832),(8,t205833)])
theorem t195934_ok : checkTreeNode 12 85 14 [1,9,0,5,7,8,3,13,0,4,2] [] [] t195934 = true := by
  dsimp only [t195934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205831_ok,t205832_ok,t205833_ok]
  decide +kernel
def t195933 : CertTree := (.conflictDup 2 4 4 7)
theorem t195933_ok : checkTreeNode 12 85 14 [1,9,13,5,7,8,3,0,0,4,2] [] [] t195933 = true := by
  decide +kernel
def t195932 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t195932_ok : checkTreeNode 12 85 14 [1,9,0,5,7,8,3,0,0,4,2] [13] [] t195932 = true := by
  decide +kernel
def t195931 : CertTree := (.branch false t205828 [(2,t205829),(5,t205830)])
theorem t195931_ok : checkTreeNode 12 85 14 [1,8,0,5,7,0,3,10,11,4,2] [] [] t195931 = true := by
  dsimp only [t195931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205828_ok,t205829_ok,t205830_ok]
  decide +kernel
def t195930 : CertTree := (.advance 5 7 t205827)
theorem t195930_ok : checkTreeNode 12 85 14 [1,8,0,5,7,11,3,10,0,4,2] [] [] t195930 = true := by
  dsimp only [t195930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205827_ok]
  decide +kernel
def t195929 : CertTree := (.branch false t205824 [(5,t205825),(8,t205826)])
theorem t195929_ok : checkTreeNode 12 85 14 [1,8,11,5,7,0,3,10,0,4,2] [] [] t195929 = true := by
  dsimp only [t195929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205824_ok,t205825_ok,t205826_ok]
  decide +kernel
def t195928 : CertTree := (.advance 6 8 t205823)
theorem t195928_ok : checkTreeNode 12 85 14 [1,8,0,5,7,10,3,11,0,4,2] [] [] t195928 = true := by
  dsimp only [t195928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205823_ok]
  decide +kernel
def t195927 : CertTree := (.conflictDup 0 3 8 11)
theorem t195927_ok : checkTreeNode 12 85 14 [1,8,10,5,7,0,3,11,13,4,2] [] [] t195927 = true := by
  decide +kernel
def t195926 : CertTree := (.conflictDup 1 4 4 7)
theorem t195926_ok : checkTreeNode 12 85 14 [1,8,10,5,7,13,3,11,0,4,2] [] [] t195926 = true := by
  decide +kernel
def t195925 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195925_ok : checkTreeNode 12 85 14 [1,8,10,5,7,0,3,11,0,4,2] [13] [] t195925 = true := by
  decide +kernel
def t175576 : CertTree := (.conflictDup 5 7 8 11)
theorem t175576_ok : checkTreeNode 12 85 13 [1,7,10,0,5,12,3,11,9,4,2] [] [] t175576 = true := by
  decide +kernel
def t175575 : CertTree := (.conflictDup 1 4 6 11)
theorem t175575_ok : checkTreeNode 12 85 13 [1,7,10,12,5,0,3,11,9,4,2] [] [] t175575 = true := by
  decide +kernel
def t175574 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t175574_ok : checkTreeNode 12 85 13 [1,7,10,0,5,0,3,11,9,4,2] [12] [] t175574 = true := by
  decide +kernel
def t175573 : CertTree := (.conflictDup 6 8 8 11)
theorem t175573_ok : checkTreeNode 12 85 13 [1,7,10,11,5,0,3,12,9,4,2] [] [] t175573 = true := by
  decide +kernel
def t175572 : CertTree := (.conflictDup 5 7 8 11)
theorem t175572_ok : checkTreeNode 12 85 13 [1,7,10,11,5,12,3,0,9,4,2] [] [] t175572 = true := by
  decide +kernel
def t175571 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t175571_ok : checkTreeNode 12 85 13 [1,7,10,11,5,0,3,0,9,4,2] [12] [] t175571 = true := by
  decide +kernel
def t175570 : CertTree := (.advance 5 7 t195980)
theorem t175570_ok : checkTreeNode 12 85 13 [1,7,0,11,5,10,3,9,0,4,2] [] [] t175570 = true := by
  dsimp only [t175570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195980_ok]
  decide +kernel
def t175569 : CertTree := (.branch false t195977 [(2,t195978),(8,t195979)])
theorem t175569_ok : checkTreeNode 12 85 13 [1,7,0,10,5,11,3,9,0,4,2] [] [] t175569 = true := by
  dsimp only [t175569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195977_ok,t195978_ok,t195979_ok]
  decide +kernel
def t175568 : CertTree := (.branch false t195974 [(5,t195975),(8,t195976)])
theorem t175568_ok : checkTreeNode 12 85 13 [1,7,11,10,5,0,3,9,0,4,2] [] [] t175568 = true := by
  dsimp only [t175568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195974_ok,t195975_ok,t195976_ok]
  decide +kernel
def t175567 : CertTree := (.branch false t195971 [(3,t195972),(8,t195973)])
theorem t175567_ok : checkTreeNode 12 85 13 [1,7,10,0,5,11,3,9,0,4,2] [] [] t175567 = true := by
  dsimp only [t175567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195971_ok,t195972_ok,t195973_ok]
  decide +kernel
def t175566 : CertTree := (.branch false t195968 [(5,t195969),(8,t195970)])
theorem t175566_ok : checkTreeNode 12 85 13 [1,7,10,11,5,0,3,9,0,4,2] [] [] t175566 = true := by
  dsimp only [t175566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195968_ok,t195969_ok,t195970_ok]
  decide +kernel
def t175565 : CertTree := (.advance 6 8 t195967)
theorem t175565_ok : checkTreeNode 12 85 13 [1,7,11,0,5,9,3,10,0,4,2] [] [] t175565 = true := by
  dsimp only [t175565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195967_ok]
  decide +kernel
def t175564 : CertTree := (.branch false t195964 [(7,t195965),(8,t195966)])
theorem t175564_ok : checkTreeNode 12 85 13 [1,7,11,10,5,9,3,0,0,4,2] [] [] t175564 = true := by
  dsimp only [t175564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195964_ok,t195965_ok,t195966_ok]
  decide +kernel
def t175563 : CertTree := (.conflictDup 4 6 8 11)
theorem t175563_ok : checkTreeNode 12 85 13 [1,7,0,9,5,12,3,10,11,4,2] [] [] t175563 = true := by
  decide +kernel
def t175562 : CertTree := (.conflictDup 2 4 7 9)
theorem t175562_ok : checkTreeNode 12 85 13 [1,7,12,9,5,0,3,10,11,4,2] [] [] t175562 = true := by
  decide +kernel
def t175561 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175561_ok : checkTreeNode 12 85 13 [1,7,0,9,5,0,3,10,11,4,2] [12] [] t175561 = true := by
  decide +kernel
def t175560 : CertTree := (.conflictDup 1 3 8 11)
theorem t175560_ok : checkTreeNode 12 85 13 [1,7,11,9,5,0,3,10,12,4,2] [] [] t175560 = true := by
  decide +kernel
def t175559 : CertTree := (.conflictDup 2 5 5 8)
theorem t175559_ok : checkTreeNode 12 85 13 [1,7,11,9,5,12,3,10,0,4,2] [] [] t175559 = true := by
  decide +kernel
def t175558 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t175558_ok : checkTreeNode 12 85 13 [1,7,11,9,5,0,3,10,0,4,2] [12] [] t175558 = true := by
  decide +kernel
def t175557 : CertTree := (.conflictDup 4 7 8 11)
theorem t175557_ok : checkTreeNode 12 85 13 [1,7,9,0,5,10,3,11,12,4,2] [] [] t175557 = true := by
  decide +kernel
def t175556 : CertTree := (.conflictDup 0 4 4 8)
theorem t175556_ok : checkTreeNode 12 85 13 [1,7,9,12,5,10,3,11,0,4,2] [] [] t175556 = true := by
  decide +kernel
def t175555 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t175555_ok : checkTreeNode 12 85 13 [1,7,9,0,5,10,3,11,0,4,2] [12] [] t175555 = true := by
  decide +kernel
def t175554 : CertTree := (.conflictDup 1 3 8 10)
theorem t175554_ok : checkTreeNode 12 85 13 [1,7,9,10,5,0,3,11,12,4,2] [] [] t175554 = true := by
  decide +kernel
def t175553 : CertTree := (.conflictDup 1 4 5 8)
theorem t175553_ok : checkTreeNode 12 85 13 [1,7,9,10,5,12,3,11,0,4,2] [] [] t175553 = true := by
  decide +kernel
def t175552 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t175552_ok : checkTreeNode 12 85 13 [1,7,9,10,5,0,3,11,0,4,2] [12] [] t175552 = true := by
  decide +kernel
def t175551 : CertTree := (.conflictDup 3 5 6 8)
theorem t175551_ok : checkTreeNode 12 85 13 [1,8,0,5,10,0,3,12,7,4,2] [] [] t175551 = true := by
  decide +kernel
def t175550 : CertTree := (.conflictDup 3 5 5 7)
theorem t175550_ok : checkTreeNode 12 85 13 [1,8,0,5,10,12,3,0,7,4,2] [] [] t175550 = true := by
  decide +kernel
def t175549 : CertTree := (.advance 8 11 t195963)
theorem t175549_ok : checkTreeNode 12 85 13 [1,8,12,5,10,0,3,0,7,4,2] [] [] t175549 = true := by
  dsimp only [t175549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195963_ok]
  decide +kernel
def t175548 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175548_ok : checkTreeNode 12 85 13 [1,8,0,5,10,0,3,0,7,4,2] [12] [] t175548 = true := by
  decide +kernel
def t175547 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t175547_ok : checkTreeNode 12 85 13 [1,8,0,5,0,11,3,7,12,4,2] [] [] t175547 = true := by
  decide +kernel
def t175546 : CertTree := (.branch false t195960 [(2,t195961),(8,t195962)])
theorem t175546_ok : checkTreeNode 12 85 13 [1,8,0,5,12,11,3,7,0,4,2] [] [] t175546 = true := by
  dsimp only [t175546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195960_ok,t195961_ok,t195962_ok]
  decide +kernel
def t175545 : CertTree := (.conflictDup 0 3 5 8)
theorem t175545_ok : checkTreeNode 12 85 13 [1,8,12,5,0,11,3,7,0,4,2] [] [] t175545 = true := by
  decide +kernel
def t175544 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175544_ok : checkTreeNode 12 85 13 [1,8,0,5,0,11,3,7,0,4,2] [12] [] t175544 = true := by
  decide +kernel
def t175543 : CertTree := (.conflictDup 3 5 8 10)
theorem t175543_ok : checkTreeNode 12 85 13 [1,8,0,5,11,0,3,7,12,4,2] [] [] t175543 = true := by
  decide +kernel
def t175542 : CertTree := (.branch false t195957 [(2,t195958),(8,t195959)])
theorem t175542_ok : checkTreeNode 12 85 13 [1,8,0,5,11,12,3,7,0,4,2] [] [] t175542 = true := by
  dsimp only [t175542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195957_ok,t195958_ok,t195959_ok]
  decide +kernel
def t175541 : CertTree := (.branch false t195954 [(5,t195955),(8,t195956)])
theorem t175541_ok : checkTreeNode 12 85 13 [1,8,12,5,11,0,3,7,0,4,2] [] [] t175541 = true := by
  dsimp only [t175541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195954_ok,t195955_ok,t195956_ok]
  decide +kernel
def t175540 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t175540_ok : checkTreeNode 12 85 13 [1,8,0,5,11,0,3,7,0,4,2] [12] [] t175540 = true := by
  decide +kernel
def t175539 : CertTree := (.conflictDup 2 4 8 10)
theorem t175539_ok : checkTreeNode 12 85 13 [1,8,11,5,0,0,3,7,12,4,2] [] [] t175539 = true := by
  decide +kernel
def t175538 : CertTree := (.branch false t195951 [(4,t195952),(8,t195953)])
theorem t175538_ok : checkTreeNode 12 85 13 [1,8,11,5,0,12,3,7,0,4,2] [] [] t175538 = true := by
  dsimp only [t175538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195951_ok,t195952_ok,t195953_ok]
  decide +kernel
def t175537 : CertTree := (.branch false t195948 [(5,t195949),(8,t195950)])
theorem t175537_ok : checkTreeNode 12 85 13 [1,8,11,5,12,0,3,7,0,4,2] [] [] t175537 = true := by
  dsimp only [t175537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195948_ok,t195949_ok,t195950_ok]
  decide +kernel
def t175536 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t175536_ok : checkTreeNode 12 85 13 [1,8,11,5,0,0,3,7,0,4,2] [12] [] t175536 = true := by
  decide +kernel
def t175535 : CertTree := (.conflictDup 6 8 8 10)
theorem t175535_ok : checkTreeNode 12 85 13 [1,8,0,5,0,7,3,12,11,4,2] [] [] t175535 = true := by
  decide +kernel
def t175534 : CertTree := (.conflictDup 3 5 8 11)
theorem t175534_ok : checkTreeNode 12 85 13 [1,8,0,5,12,7,3,0,11,4,2] [] [] t175534 = true := by
  decide +kernel
def t175533 : CertTree := (.conflictDup 2 4 8 11)
theorem t175533_ok : checkTreeNode 12 85 13 [1,8,12,5,0,7,3,0,11,4,2] [] [] t175533 = true := by
  decide +kernel
def t175532 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175532_ok : checkTreeNode 12 85 13 [1,8,0,5,0,7,3,0,11,4,2] [12] [] t175532 = true := by
  decide +kernel
def t175531 : CertTree := (.branch false t195945 [(2,t195946),(4,t195947)])
theorem t175531_ok : checkTreeNode 12 85 13 [1,8,0,5,0,7,3,11,12,4,2] [] [] t175531 = true := by
  dsimp only [t175531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195945_ok,t195946_ok,t195947_ok]
  decide +kernel
def t175530 : CertTree := (.branch false t195942 [(2,t195943),(8,t195944)])
theorem t175530_ok : checkTreeNode 12 85 13 [1,8,0,5,12,7,3,11,0,4,2] [] [] t175530 = true := by
  dsimp only [t175530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195942_ok,t195943_ok,t195944_ok]
  decide +kernel
def t175529 : CertTree := (.conflictDup 0 3 5 8)
theorem t175529_ok : checkTreeNode 12 85 13 [1,8,12,5,0,7,3,11,0,4,2] [] [] t175529 = true := by
  decide +kernel
def t175528 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175528_ok : checkTreeNode 12 85 13 [1,8,0,5,0,7,3,11,0,4,2] [12] [] t175528 = true := by
  decide +kernel
def t175527 : CertTree := (.conflictDup 4 6 8 11)
theorem t175527_ok : checkTreeNode 12 85 13 [1,8,0,5,11,7,3,0,12,4,2] [] [] t175527 = true := by
  decide +kernel
def t175526 : CertTree := (.branch false t195939 [(2,t195940),(8,t195941)])
theorem t175526_ok : checkTreeNode 12 85 13 [1,8,0,5,11,7,3,12,0,4,2] [] [] t175526 = true := by
  dsimp only [t175526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195939_ok,t195940_ok,t195941_ok]
  decide +kernel
def t175525 : CertTree := (.conflictDup 0 3 4 7)
theorem t175525_ok : checkTreeNode 12 85 13 [1,8,12,5,11,7,3,0,0,4,2] [] [] t175525 = true := by
  decide +kernel
def t175524 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t175524_ok : checkTreeNode 12 85 13 [1,8,0,5,11,7,3,0,0,4,2] [12] [] t175524 = true := by
  decide +kernel
def t175523 : CertTree := (.conflictDup 2 4 8 10)
theorem t175523_ok : checkTreeNode 12 85 13 [1,8,11,5,0,7,3,0,12,4,2] [] [] t175523 = true := by
  decide +kernel
def t175522 : CertTree := (.branch false t195936 [(4,t195937),(8,t195938)])
theorem t175522_ok : checkTreeNode 12 85 13 [1,8,11,5,0,7,3,12,0,4,2] [] [] t175522 = true := by
  dsimp only [t175522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195936_ok,t195937_ok,t195938_ok]
  decide +kernel
def t175521 : CertTree := (.conflictDup 1 3 4 6)
theorem t175521_ok : checkTreeNode 12 85 13 [1,8,11,5,12,7,3,0,0,4,2] [] [] t175521 = true := by
  decide +kernel
def t175520 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t175520_ok : checkTreeNode 12 85 13 [1,8,11,5,0,7,3,0,0,4,2] [12] [] t175520 = true := by
  decide +kernel
def t175519 : CertTree := (.branch false t195932 [(2,t195933),(7,t195934),(8,t195935)])
theorem t175519_ok : checkTreeNode 12 85 13 [1,9,0,5,7,8,3,0,0,4,2] [] [] t175519 = true := by
  dsimp only [t175519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195932_ok,t195933_ok,t195934_ok,t195935_ok]
  decide +kernel
def t175518 : CertTree := (.advance 6 8 t195931)
theorem t175518_ok : checkTreeNode 12 85 13 [1,8,0,5,7,0,3,10,11,4,2] [] [] t175518 = true := by
  dsimp only [t175518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195931_ok]
  decide +kernel
def t175517 : CertTree := (.advance 6 8 t195930)
theorem t175517_ok : checkTreeNode 12 85 13 [1,8,0,5,7,11,3,10,0,4,2] [] [] t175517 = true := by
  dsimp only [t175517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195930_ok]
  decide +kernel
def t175516 : CertTree := (.advance 6 8 t195929)
theorem t175516_ok : checkTreeNode 12 85 13 [1,8,11,5,7,0,3,10,0,4,2] [] [] t175516 = true := by
  dsimp only [t175516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195929_ok]
  decide +kernel
def t175515 : CertTree := (.advance 5 7 t195928)
theorem t175515_ok : checkTreeNode 12 85 13 [1,8,0,5,7,10,3,11,0,4,2] [] [] t175515 = true := by
  dsimp only [t175515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195928_ok]
  decide +kernel
def t175514 : CertTree := (.branch false t195925 [(5,t195926),(8,t195927)])
theorem t175514_ok : checkTreeNode 12 85 13 [1,8,10,5,7,0,3,11,0,4,2] [] [] t175514 = true := by
  dsimp only [t175514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195925_ok,t195926_ok,t195927_ok]
  decide +kernel
def t141914 : CertTree := (.branch false t175574 [(3,t175575),(5,t175576)])
theorem t141914_ok : checkTreeNode 12 85 12 [1,7,10,0,5,0,3,11,9,4,2] [] [] t141914 = true := by
  dsimp only [t141914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175574_ok,t175575_ok,t175576_ok]
  decide +kernel
def t141913 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t141913_ok : checkTreeNode 12 85 12 [1,7,10,0,5,11,3,0,9,4,2] [] [] t141913 = true := by
  decide +kernel
def t141912 : CertTree := (.branch false t175571 [(5,t175572),(7,t175573)])
theorem t141912_ok : checkTreeNode 12 85 12 [1,7,10,11,5,0,3,0,9,4,2] [] [] t141912 = true := by
  dsimp only [t141912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175571_ok,t175572_ok,t175573_ok]
  decide +kernel
def t141911 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t141911_ok : checkTreeNode 12 85 12 [1,7,10,0,5,0,3,0,9,4,2] [11] [] t141911 = true := by
  decide +kernel
def t141910 : CertTree := (.conflictDup 4 6 8 11)
theorem t141910_ok : checkTreeNode 12 85 12 [1,7,0,0,5,11,3,9,10,4,2] [] [] t141910 = true := by
  decide +kernel
def t141909 : CertTree := (.conflictDup 3 5 8 11)
theorem t141909_ok : checkTreeNode 12 85 12 [1,7,0,11,5,0,3,9,10,4,2] [] [] t141909 = true := by
  decide +kernel
def t141908 : CertTree := (.conflictDup 0 3 7 9)
theorem t141908_ok : checkTreeNode 12 85 12 [1,7,11,0,5,0,3,9,10,4,2] [] [] t141908 = true := by
  decide +kernel
def t141907 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141907_ok : checkTreeNode 12 85 12 [1,7,0,0,5,0,3,9,10,4,2] [11] [] t141907 = true := by
  decide +kernel
def t141906 : CertTree := (.conflictDup 4 6 8 10)
theorem t141906_ok : checkTreeNode 12 85 12 [1,7,0,0,5,10,3,9,11,4,2] [] [] t141906 = true := by
  decide +kernel
def t141905 : CertTree := (.advance 6 8 t175570)
theorem t141905_ok : checkTreeNode 12 85 12 [1,7,0,11,5,10,3,9,0,4,2] [] [] t141905 = true := by
  dsimp only [t141905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175570_ok]
  decide +kernel
def t141904 : CertTree := (.conflictDup 1 3 4 7)
theorem t141904_ok : checkTreeNode 12 85 12 [1,7,11,0,5,10,3,9,0,4,2] [] [] t141904 = true := by
  decide +kernel
def t141903 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t141903_ok : checkTreeNode 12 85 12 [1,7,0,0,5,10,3,9,0,4,2] [11] [] t141903 = true := by
  decide +kernel
def t141902 : CertTree := (.conflictDup 3 5 8 10)
theorem t141902_ok : checkTreeNode 12 85 12 [1,7,0,10,5,0,3,9,11,4,2] [] [] t141902 = true := by
  decide +kernel
def t141901 : CertTree := (.advance 6 8 t175569)
theorem t141901_ok : checkTreeNode 12 85 12 [1,7,0,10,5,11,3,9,0,4,2] [] [] t141901 = true := by
  dsimp only [t141901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175569_ok]
  decide +kernel
def t141900 : CertTree := (.advance 6 8 t175568)
theorem t141900_ok : checkTreeNode 12 85 12 [1,7,11,10,5,0,3,9,0,4,2] [] [] t141900 = true := by
  dsimp only [t141900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175568_ok]
  decide +kernel
def t141899 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t141899_ok : checkTreeNode 12 85 12 [1,7,0,10,5,0,3,9,0,4,2] [11] [] t141899 = true := by
  decide +kernel
def t141898 : CertTree := (.conflictDup 1 3 8 11)
theorem t141898_ok : checkTreeNode 12 85 12 [1,7,10,0,5,0,3,9,11,4,2] [] [] t141898 = true := by
  decide +kernel
def t141897 : CertTree := (.advance 6 8 t175567)
theorem t141897_ok : checkTreeNode 12 85 12 [1,7,10,0,5,11,3,9,0,4,2] [] [] t141897 = true := by
  dsimp only [t141897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175567_ok]
  decide +kernel
def t141896 : CertTree := (.advance 6 8 t175566)
theorem t141896_ok : checkTreeNode 12 85 12 [1,7,10,11,5,0,3,9,0,4,2] [] [] t141896 = true := by
  dsimp only [t141896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175566_ok]
  decide +kernel
def t141895 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t141895_ok : checkTreeNode 12 85 12 [1,7,10,0,5,0,3,9,0,4,2] [11] [] t141895 = true := by
  decide +kernel
def t141894 : CertTree := (.conflictDup 4 7 8 11)
theorem t141894_ok : checkTreeNode 12 85 12 [1,7,0,0,5,9,3,10,11,4,2] [] [] t141894 = true := by
  decide +kernel
def t141893 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t141893_ok : checkTreeNode 12 85 12 [1,7,0,11,5,9,3,10,0,4,2] [] [] t141893 = true := by
  decide +kernel
def t141892 : CertTree := (.advance 5 7 t175565)
theorem t141892_ok : checkTreeNode 12 85 12 [1,7,11,0,5,9,3,10,0,4,2] [] [] t141892 = true := by
  dsimp only [t141892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175565_ok]
  decide +kernel
def t141891 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t141891_ok : checkTreeNode 12 85 12 [1,7,0,0,5,9,3,10,0,4,2] [11] [] t141891 = true := by
  decide +kernel
def t141890 : CertTree := (.conflictDup 4 7 8 11)
theorem t141890_ok : checkTreeNode 12 85 12 [1,7,0,10,5,9,3,0,11,4,2] [] [] t141890 = true := by
  decide +kernel
def t141889 : CertTree := (.conflictDup 4 6 6 8)
theorem t141889_ok : checkTreeNode 12 85 12 [1,7,0,10,5,9,3,11,0,4,2] [] [] t141889 = true := by
  decide +kernel
def t141888 : CertTree := (.advance 5 7 t175564)
theorem t141888_ok : checkTreeNode 12 85 12 [1,7,11,10,5,9,3,0,0,4,2] [] [] t141888 = true := by
  dsimp only [t141888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175564_ok]
  decide +kernel
def t141887 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t141887_ok : checkTreeNode 12 85 12 [1,7,0,10,5,9,3,0,0,4,2] [11] [] t141887 = true := by
  decide +kernel
def t141886 : CertTree := (.branch false t175561 [(2,t175562),(5,t175563)])
theorem t141886_ok : checkTreeNode 12 85 12 [1,7,0,9,5,0,3,10,11,4,2] [] [] t141886 = true := by
  dsimp only [t141886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175561_ok,t175562_ok,t175563_ok]
  decide +kernel
def t141885 : CertTree := (.conflictDup 3 5 5 7)
theorem t141885_ok : checkTreeNode 12 85 12 [1,7,0,9,5,11,3,10,0,4,2] [] [] t141885 = true := by
  decide +kernel
def t141884 : CertTree := (.branch false t175558 [(5,t175559),(8,t175560)])
theorem t141884_ok : checkTreeNode 12 85 12 [1,7,11,9,5,0,3,10,0,4,2] [] [] t141884 = true := by
  dsimp only [t141884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175558_ok,t175559_ok,t175560_ok]
  decide +kernel
def t141883 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t141883_ok : checkTreeNode 12 85 12 [1,7,0,9,5,0,3,10,0,4,2] [11] [] t141883 = true := by
  decide +kernel
def t141882 : CertTree := (.conflictDup 4 6 8 10)
theorem t141882_ok : checkTreeNode 12 85 12 [1,7,0,9,5,10,3,0,11,4,2] [] [] t141882 = true := by
  decide +kernel
def t141881 : CertTree := (.conflictDup 3 5 6 8)
theorem t141881_ok : checkTreeNode 12 85 12 [1,7,0,9,5,10,3,11,0,4,2] [] [] t141881 = true := by
  decide +kernel
def t141880 : CertTree := (.conflictDup 1 3 4 7)
theorem t141880_ok : checkTreeNode 12 85 12 [1,7,11,9,5,10,3,0,0,4,2] [] [] t141880 = true := by
  decide +kernel
def t141879 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t141879_ok : checkTreeNode 12 85 12 [1,7,0,9,5,10,3,0,0,4,2] [11] [] t141879 = true := by
  decide +kernel
def t141878 : CertTree := (.conflictDup 1 3 8 11)
theorem t141878_ok : checkTreeNode 12 85 12 [1,7,10,9,5,0,3,0,11,4,2] [] [] t141878 = true := by
  decide +kernel
def t141877 : CertTree := (.conflictDup 3 5 6 8)
theorem t141877_ok : checkTreeNode 12 85 12 [1,7,10,9,5,0,3,11,0,4,2] [] [] t141877 = true := by
  decide +kernel
def t141876 : CertTree := (.conflictDup 3 5 5 7)
theorem t141876_ok : checkTreeNode 12 85 12 [1,7,10,9,5,11,3,0,0,4,2] [] [] t141876 = true := by
  decide +kernel
def t141875 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141875_ok : checkTreeNode 12 85 12 [1,7,10,9,5,0,3,0,0,4,2] [11] [] t141875 = true := by
  decide +kernel
def t141874 : CertTree := (.conflictDup 0 3 8 11)
theorem t141874_ok : checkTreeNode 12 85 12 [1,7,9,0,5,0,3,10,11,4,2] [] [] t141874 = true := by
  decide +kernel
def t141873 : CertTree := (.conflictDup 1 3 4 6)
theorem t141873_ok : checkTreeNode 12 85 12 [1,7,9,0,5,11,3,10,0,4,2] [] [] t141873 = true := by
  decide +kernel
def t141872 : CertTree := (.conflictDup 1 3 3 5)
theorem t141872_ok : checkTreeNode 12 85 12 [1,7,9,11,5,0,3,10,0,4,2] [] [] t141872 = true := by
  decide +kernel
def t141871 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t141871_ok : checkTreeNode 12 85 12 [1,7,9,0,5,0,3,10,0,4,2] [11] [] t141871 = true := by
  decide +kernel
def t141870 : CertTree := (.conflictDup 0 3 8 11)
theorem t141870_ok : checkTreeNode 12 85 12 [1,7,9,0,5,10,3,0,11,4,2] [] [] t141870 = true := by
  decide +kernel
def t141869 : CertTree := (.branch false t175555 [(3,t175556),(8,t175557)])
theorem t141869_ok : checkTreeNode 12 85 12 [1,7,9,0,5,10,3,11,0,4,2] [] [] t141869 = true := by
  dsimp only [t141869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175555_ok,t175556_ok,t175557_ok]
  decide +kernel
def t141868 : CertTree := (.conflictDup 1 3 3 5)
theorem t141868_ok : checkTreeNode 12 85 12 [1,7,9,11,5,10,3,0,0,4,2] [] [] t141868 = true := by
  decide +kernel
def t141867 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t141867_ok : checkTreeNode 12 85 12 [1,7,9,0,5,10,3,0,0,4,2] [11] [] t141867 = true := by
  decide +kernel
def t141866 : CertTree := (.conflictDup 0 3 8 11)
theorem t141866_ok : checkTreeNode 12 85 12 [1,7,9,10,5,0,3,0,11,4,2] [] [] t141866 = true := by
  decide +kernel
def t141865 : CertTree := (.branch false t175552 [(5,t175553),(8,t175554)])
theorem t141865_ok : checkTreeNode 12 85 12 [1,7,9,10,5,0,3,11,0,4,2] [] [] t141865 = true := by
  dsimp only [t141865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175552_ok,t175553_ok,t175554_ok]
  decide +kernel
def t141864 : CertTree := (.conflictDup 2 4 4 7)
theorem t141864_ok : checkTreeNode 12 85 12 [1,7,9,10,5,11,3,0,0,4,2] [] [] t141864 = true := by
  decide +kernel
def t141863 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141863_ok : checkTreeNode 12 85 12 [1,7,9,10,5,0,3,0,0,4,2] [11] [] t141863 = true := by
  decide +kernel
def t141862 : CertTree := (.branch false t175548 [(2,t175549),(5,t175550),(7,t175551)])
theorem t141862_ok : checkTreeNode 12 85 12 [1,8,0,5,10,0,3,0,7,4,2] [] [] t141862 = true := by
  dsimp only [t141862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175548_ok,t175549_ok,t175550_ok,t175551_ok]
  decide +kernel
def t141861 : CertTree := (.dual 10000 [(526,p 0x9a239482c418820c2),(1053,p 0x89e294824418820c2)] [])
theorem t141861_ok : checkTreeNode 12 85 12 [1,8,0,5,0,0,3,7,11,4,2] [] [] t141861 = true := by
  decide +kernel
def t141860 : CertTree := (.branch false t175544 [(2,t175545),(4,t175546),(8,t175547)])
theorem t141860_ok : checkTreeNode 12 85 12 [1,8,0,5,0,11,3,7,0,4,2] [] [] t141860 = true := by
  dsimp only [t141860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175544_ok,t175545_ok,t175546_ok,t175547_ok]
  decide +kernel
def t141859 : CertTree := (.branch false t175540 [(2,t175541),(5,t175542),(8,t175543)])
theorem t141859_ok : checkTreeNode 12 85 12 [1,8,0,5,11,0,3,7,0,4,2] [] [] t141859 = true := by
  dsimp only [t141859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175540_ok,t175541_ok,t175542_ok,t175543_ok]
  decide +kernel
def t141858 : CertTree := (.branch false t175536 [(4,t175537),(5,t175538),(8,t175539)])
theorem t141858_ok : checkTreeNode 12 85 12 [1,8,11,5,0,0,3,7,0,4,2] [] [] t141858 = true := by
  dsimp only [t141858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175536_ok,t175537_ok,t175538_ok,t175539_ok]
  decide +kernel
def t141857 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t141857_ok : checkTreeNode 12 85 12 [1,8,0,5,0,0,3,7,0,4,2] [11] [] t141857 = true := by
  decide +kernel
def t141856 : CertTree := (.branch false t175532 [(2,t175533),(4,t175534),(7,t175535)])
theorem t141856_ok : checkTreeNode 12 85 12 [1,8,0,5,0,7,3,0,11,4,2] [] [] t141856 = true := by
  dsimp only [t141856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175532_ok,t175533_ok,t175534_ok,t175535_ok]
  decide +kernel
def t141855 : CertTree := (.branch false t175528 [(2,t175529),(4,t175530),(8,t175531)])
theorem t141855_ok : checkTreeNode 12 85 12 [1,8,0,5,0,7,3,11,0,4,2] [] [] t141855 = true := by
  dsimp only [t141855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175528_ok,t175529_ok,t175530_ok,t175531_ok]
  decide +kernel
def t141854 : CertTree := (.branch false t175524 [(2,t175525),(7,t175526),(8,t175527)])
theorem t141854_ok : checkTreeNode 12 85 12 [1,8,0,5,11,7,3,0,0,4,2] [] [] t141854 = true := by
  dsimp only [t141854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175524_ok,t175525_ok,t175526_ok,t175527_ok]
  decide +kernel
def t141853 : CertTree := (.branch false t175520 [(4,t175521),(7,t175522),(8,t175523)])
theorem t141853_ok : checkTreeNode 12 85 12 [1,8,11,5,0,7,3,0,0,4,2] [] [] t141853 = true := by
  dsimp only [t141853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175520_ok,t175521_ok,t175522_ok,t175523_ok]
  decide +kernel
def t141852 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141852_ok : checkTreeNode 12 85 12 [1,8,0,5,0,7,3,0,0,4,2] [11] [] t141852 = true := by
  decide +kernel
def t141851 : CertTree := (.advance 3 5 t175519)
theorem t141851_ok : checkTreeNode 12 85 12 [1,9,0,5,7,8,3,0,0,4,2] [] [] t141851 = true := by
  dsimp only [t141851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175519_ok]
  decide +kernel
def t141850 : CertTree := (.conflictDup 6 8 8 10)
theorem t141850_ok : checkTreeNode 12 85 12 [1,8,0,5,7,0,3,11,10,4,2] [] [] t141850 = true := by
  decide +kernel
def t141849 : CertTree := (.conflictDup 5 7 8 10)
theorem t141849_ok : checkTreeNode 12 85 12 [1,8,0,5,7,11,3,0,10,4,2] [] [] t141849 = true := by
  decide +kernel
def t141848 : CertTree := (.conflictDup 2 4 8 11)
theorem t141848_ok : checkTreeNode 12 85 12 [1,8,11,5,7,0,3,0,10,4,2] [] [] t141848 = true := by
  decide +kernel
def t141847 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141847_ok : checkTreeNode 12 85 12 [1,8,0,5,7,0,3,0,10,4,2] [11] [] t141847 = true := by
  decide +kernel
def t141846 : CertTree := (.advance 3 5 t175518)
theorem t141846_ok : checkTreeNode 12 85 12 [1,8,0,5,7,0,3,10,11,4,2] [] [] t141846 = true := by
  dsimp only [t141846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175518_ok]
  decide +kernel
def t141845 : CertTree := (.advance 3 5 t175517)
theorem t141845_ok : checkTreeNode 12 85 12 [1,8,0,5,7,11,3,10,0,4,2] [] [] t141845 = true := by
  dsimp only [t141845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175517_ok]
  decide +kernel
def t141844 : CertTree := (.advance 3 5 t175516)
theorem t141844_ok : checkTreeNode 12 85 12 [1,8,11,5,7,0,3,10,0,4,2] [] [] t141844 = true := by
  dsimp only [t141844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175516_ok]
  decide +kernel
def t141843 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t141843_ok : checkTreeNode 12 85 12 [1,8,0,5,7,0,3,10,0,4,2] [11] [] t141843 = true := by
  decide +kernel
def t141842 : CertTree := (.conflictDup 4 6 8 11)
theorem t141842_ok : checkTreeNode 12 85 12 [1,8,0,5,7,10,3,0,11,4,2] [] [] t141842 = true := by
  decide +kernel
def t141841 : CertTree := (.advance 3 5 t175515)
theorem t141841_ok : checkTreeNode 12 85 12 [1,8,0,5,7,10,3,11,0,4,2] [] [] t141841 = true := by
  dsimp only [t141841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175515_ok]
  decide +kernel
def t141840 : CertTree := (.conflictDup 0 3 4 7)
theorem t141840_ok : checkTreeNode 12 85 12 [1,8,11,5,7,10,3,0,0,4,2] [] [] t141840 = true := by
  decide +kernel
def t141839 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t141839_ok : checkTreeNode 12 85 12 [1,8,0,5,7,10,3,0,0,4,2] [11] [] t141839 = true := by
  decide +kernel
def t141838 : CertTree := (.conflictDup 2 4 8 10)
theorem t141838_ok : checkTreeNode 12 85 12 [1,8,10,5,7,0,3,0,11,4,2] [] [] t141838 = true := by
  decide +kernel
def t141837 : CertTree := (.advance 3 5 t175514)
theorem t141837_ok : checkTreeNode 12 85 12 [1,8,10,5,7,0,3,11,0,4,2] [] [] t141837 = true := by
  dsimp only [t141837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175514_ok]
  decide +kernel
def t141836 : CertTree := (.conflictDup 1 3 4 6)
theorem t141836_ok : checkTreeNode 12 85 12 [1,8,10,5,7,11,3,0,0,4,2] [] [] t141836 = true := by
  decide +kernel
def t141835 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141835_ok : checkTreeNode 12 85 12 [1,8,10,5,7,0,3,0,0,4,2] [11] [] t141835 = true := by
  decide +kernel
def t102970 : CertTree := (.conflictDup 6 8 8 10)
theorem t102970_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,3,10,9,4,2] [] [] t102970 = true := by
  decide +kernel
def t102969 : CertTree := (.conflictDup 4 6 8 11)
theorem t102969_ok : checkTreeNode 12 85 11 [1,7,0,0,5,10,3,0,9,4,2] [] [] t102969 = true := by
  decide +kernel
def t102968 : CertTree := (.conflictDup 3 5 8 11)
theorem t102968_ok : checkTreeNode 12 85 11 [1,7,0,10,5,0,3,0,9,4,2] [] [] t102968 = true := by
  decide +kernel
def t102967 : CertTree := (.branch false t141911 [(3,t141912),(5,t141913),(7,t141914)])
theorem t102967_ok : checkTreeNode 12 85 11 [1,7,10,0,5,0,3,0,9,4,2] [] [] t102967 = true := by
  dsimp only [t102967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141911_ok,t141912_ok,t141913_ok,t141914_ok]
  decide +kernel
def t102966 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t102966_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,3,0,9,4,2] [10] [] t102966 = true := by
  decide +kernel
def t102965 : CertTree := (.branch false t141907 [(2,t141908),(3,t141909),(5,t141910)])
theorem t102965_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,3,9,10,4,2] [] [] t102965 = true := by
  dsimp only [t102965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141907_ok,t141908_ok,t141909_ok,t141910_ok]
  decide +kernel
def t102964 : CertTree := (.branch false t141903 [(2,t141904),(3,t141905),(8,t141906)])
theorem t102964_ok : checkTreeNode 12 85 11 [1,7,0,0,5,10,3,9,0,4,2] [] [] t102964 = true := by
  dsimp only [t102964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141903_ok,t141904_ok,t141905_ok,t141906_ok]
  decide +kernel
def t102963 : CertTree := (.branch false t141899 [(2,t141900),(5,t141901),(8,t141902)])
theorem t102963_ok : checkTreeNode 12 85 11 [1,7,0,10,5,0,3,9,0,4,2] [] [] t102963 = true := by
  dsimp only [t102963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141899_ok,t141900_ok,t141901_ok,t141902_ok]
  decide +kernel
def t102962 : CertTree := (.branch false t141895 [(3,t141896),(5,t141897),(8,t141898)])
theorem t102962_ok : checkTreeNode 12 85 11 [1,7,10,0,5,0,3,9,0,4,2] [] [] t102962 = true := by
  dsimp only [t102962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141895_ok,t141896_ok,t141897_ok,t141898_ok]
  decide +kernel
def t102961 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t102961_ok : checkTreeNode 12 85 11 [1,7,0,0,5,0,3,9,0,4,2] [10] [] t102961 = true := by
  decide +kernel
def t102960 : CertTree := (.conflictDup 4 6 8 10)
theorem t102960_ok : checkTreeNode 12 85 11 [1,7,0,0,5,9,3,0,10,4,2] [] [] t102960 = true := by
  decide +kernel
def t102959 : CertTree := (.branch false t141891 [(2,t141892),(3,t141893),(8,t141894)])
theorem t102959_ok : checkTreeNode 12 85 11 [1,7,0,0,5,9,3,10,0,4,2] [] [] t102959 = true := by
  dsimp only [t102959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141891_ok,t141892_ok,t141893_ok,t141894_ok]
  decide +kernel
def t102958 : CertTree := (.branch false t141887 [(2,t141888),(7,t141889),(8,t141890)])
theorem t102958_ok : checkTreeNode 12 85 11 [1,7,0,10,5,9,3,0,0,4,2] [] [] t102958 = true := by
  dsimp only [t102958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141887_ok,t141888_ok,t141889_ok,t141890_ok]
  decide +kernel
def t102957 : CertTree := (.conflictDup 1 3 4 7)
theorem t102957_ok : checkTreeNode 12 85 11 [1,7,10,0,5,9,3,0,0,4,2] [] [] t102957 = true := by
  decide +kernel
def t102956 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t102956_ok : checkTreeNode 12 85 11 [1,7,0,0,5,9,3,0,0,4,2] [10] [] t102956 = true := by
  decide +kernel
def t102955 : CertTree := (.conflictDup 3 5 8 10)
theorem t102955_ok : checkTreeNode 12 85 11 [1,7,0,9,5,0,3,0,10,4,2] [] [] t102955 = true := by
  decide +kernel
def t102954 : CertTree := (.branch false t141883 [(2,t141884),(5,t141885),(8,t141886)])
theorem t102954_ok : checkTreeNode 12 85 11 [1,7,0,9,5,0,3,10,0,4,2] [] [] t102954 = true := by
  dsimp only [t102954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141883_ok,t141884_ok,t141885_ok,t141886_ok]
  decide +kernel
def t102953 : CertTree := (.branch false t141879 [(2,t141880),(7,t141881),(8,t141882)])
theorem t102953_ok : checkTreeNode 12 85 11 [1,7,0,9,5,10,3,0,0,4,2] [] [] t102953 = true := by
  dsimp only [t102953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141879_ok,t141880_ok,t141881_ok,t141882_ok]
  decide +kernel
def t102952 : CertTree := (.branch false t141875 [(5,t141876),(7,t141877),(8,t141878)])
theorem t102952_ok : checkTreeNode 12 85 11 [1,7,10,9,5,0,3,0,0,4,2] [] [] t102952 = true := by
  dsimp only [t102952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141875_ok,t141876_ok,t141877_ok,t141878_ok]
  decide +kernel
def t102951 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102951_ok : checkTreeNode 12 85 11 [1,7,0,9,5,0,3,0,0,4,2] [10] [] t102951 = true := by
  decide +kernel
def t102950 : CertTree := (.conflictDup 1 3 8 11)
theorem t102950_ok : checkTreeNode 12 85 11 [1,7,9,0,5,0,3,0,10,4,2] [] [] t102950 = true := by
  decide +kernel
def t102949 : CertTree := (.branch false t141871 [(3,t141872),(5,t141873),(8,t141874)])
theorem t102949_ok : checkTreeNode 12 85 11 [1,7,9,0,5,0,3,10,0,4,2] [] [] t102949 = true := by
  dsimp only [t102949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141871_ok,t141872_ok,t141873_ok,t141874_ok]
  decide +kernel
def t102948 : CertTree := (.branch false t141867 [(3,t141868),(7,t141869),(8,t141870)])
theorem t102948_ok : checkTreeNode 12 85 11 [1,7,9,0,5,10,3,0,0,4,2] [] [] t102948 = true := by
  dsimp only [t102948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141867_ok,t141868_ok,t141869_ok,t141870_ok]
  decide +kernel
def t102947 : CertTree := (.branch false t141863 [(5,t141864),(7,t141865),(8,t141866)])
theorem t102947_ok : checkTreeNode 12 85 11 [1,7,9,10,5,0,3,0,0,4,2] [] [] t102947 = true := by
  dsimp only [t102947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141863_ok,t141864_ok,t141865_ok,t141866_ok]
  decide +kernel
def t102946 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102946_ok : checkTreeNode 12 85 11 [1,7,9,0,5,0,3,0,0,4,2] [10] [] t102946 = true := by
  decide +kernel
def t102945 : CertTree := (.conflictDup 6 8 8 11)
theorem t102945_ok : checkTreeNode 12 85 11 [1,8,0,5,0,0,3,10,7,4,2] [] [] t102945 = true := by
  decide +kernel
def t102944 : CertTree := (.conflictDup 5 7 8 11)
theorem t102944_ok : checkTreeNode 12 85 11 [1,8,0,5,0,10,3,0,7,4,2] [] [] t102944 = true := by
  decide +kernel
def t102943 : CertTree := (.advance 8 10 t141862)
theorem t102943_ok : checkTreeNode 12 85 11 [1,8,0,5,10,0,3,0,7,4,2] [] [] t102943 = true := by
  dsimp only [t102943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141862_ok]
  decide +kernel
def t102942 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t102942_ok : checkTreeNode 12 85 11 [1,8,10,5,0,0,3,0,7,4,2] [] [] t102942 = true := by
  decide +kernel
def t102941 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t102941_ok : checkTreeNode 12 85 11 [1,8,0,5,0,0,3,0,7,4,2] [10] [] t102941 = true := by
  decide +kernel
def t102940 : CertTree := (.branch false t141857 [(2,t141858),(4,t141859),(5,t141860),(8,t141861)])
theorem t102940_ok : checkTreeNode 12 85 11 [1,8,0,5,0,0,3,7,0,4,2] [] [] t102940 = true := by
  dsimp only [t102940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141857_ok,t141858_ok,t141859_ok,t141860_ok,t141861_ok]
  decide +kernel
def t102939 : CertTree := (.branch false t141852 [(2,t141853),(4,t141854),(7,t141855),(8,t141856)])
theorem t102939_ok : checkTreeNode 12 85 11 [1,8,0,5,0,7,3,0,0,4,2] [] [] t102939 = true := by
  dsimp only [t102939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141852_ok,t141853_ok,t141854_ok,t141855_ok,t141856_ok]
  decide +kernel
def t102938 : CertTree := (.advance 5 7 t141851)
theorem t102938_ok : checkTreeNode 12 85 11 [1,9,0,5,7,8,3,0,0,4,2] [] [] t102938 = true := by
  dsimp only [t102938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141851_ok]
  decide +kernel
def t102937 : CertTree := (.branch false t141847 [(2,t141848),(5,t141849),(7,t141850)])
theorem t102937_ok : checkTreeNode 12 85 11 [1,8,0,5,7,0,3,0,10,4,2] [] [] t102937 = true := by
  dsimp only [t102937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141847_ok,t141848_ok,t141849_ok,t141850_ok]
  decide +kernel
def t102936 : CertTree := (.branch false t141843 [(2,t141844),(5,t141845),(8,t141846)])
theorem t102936_ok : checkTreeNode 12 85 11 [1,8,0,5,7,0,3,10,0,4,2] [] [] t102936 = true := by
  dsimp only [t102936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141843_ok,t141844_ok,t141845_ok,t141846_ok]
  decide +kernel
def t102935 : CertTree := (.branch false t141839 [(2,t141840),(7,t141841),(8,t141842)])
theorem t102935_ok : checkTreeNode 12 85 11 [1,8,0,5,7,10,3,0,0,4,2] [] [] t102935 = true := by
  dsimp only [t102935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141839_ok,t141840_ok,t141841_ok,t141842_ok]
  decide +kernel
def t102934 : CertTree := (.branch false t141835 [(5,t141836),(7,t141837),(8,t141838)])
theorem t102934_ok : checkTreeNode 12 85 11 [1,8,10,5,7,0,3,0,0,4,2] [] [] t102934 = true := by
  dsimp only [t102934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141835_ok,t141836_ok,t141837_ok,t141838_ok]
  decide +kernel
def t102933 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102933_ok : checkTreeNode 12 85 11 [1,8,0,5,7,0,3,0,0,4,2] [10] [] t102933 = true := by
  decide +kernel
def t65046 : CertTree := (.branch false t102966 [(2,t102967),(3,t102968),(5,t102969),(7,t102970)])
theorem t65046_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,3,0,9,4,2] [] [] t65046 = true := by
  dsimp only [t65046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102966_ok,t102967_ok,t102968_ok,t102969_ok,t102970_ok]
  decide +kernel
def t65045 : CertTree := (.branch false t102961 [(2,t102962),(3,t102963),(5,t102964),(8,t102965)])
theorem t65045_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,3,9,0,4,2] [] [] t65045 = true := by
  dsimp only [t65045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102961_ok,t102962_ok,t102963_ok,t102964_ok,t102965_ok]
  decide +kernel
def t65044 : CertTree := (.branch false t102956 [(2,t102957),(3,t102958),(7,t102959),(8,t102960)])
theorem t65044_ok : checkTreeNode 12 85 10 [1,7,0,0,5,9,3,0,0,4,2] [] [] t65044 = true := by
  dsimp only [t65044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102956_ok,t102957_ok,t102958_ok,t102959_ok,t102960_ok]
  decide +kernel
def t65043 : CertTree := (.branch false t102951 [(2,t102952),(5,t102953),(7,t102954),(8,t102955)])
theorem t65043_ok : checkTreeNode 12 85 10 [1,7,0,9,5,0,3,0,0,4,2] [] [] t65043 = true := by
  dsimp only [t65043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102951_ok,t102952_ok,t102953_ok,t102954_ok,t102955_ok]
  decide +kernel
def t65042 : CertTree := (.branch false t102946 [(3,t102947),(5,t102948),(7,t102949),(8,t102950)])
theorem t65042_ok : checkTreeNode 12 85 10 [1,7,9,0,5,0,3,0,0,4,2] [] [] t65042 = true := by
  dsimp only [t65042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102946_ok,t102947_ok,t102948_ok,t102949_ok,t102950_ok]
  decide +kernel
def t65041 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t65041_ok : checkTreeNode 12 85 10 [1,7,0,0,5,0,3,0,0,4,2] [9] [] t65041 = true := by
  decide +kernel
def t65040 : CertTree := (.branch false t102941 [(2,t102942),(4,t102943),(5,t102944),(7,t102945)])
theorem t65040_ok : checkTreeNode 12 85 10 [1,8,0,5,0,0,3,0,7,4,2] [] [] t65040 = true := by
  dsimp only [t65040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102941_ok,t102942_ok,t102943_ok,t102944_ok,t102945_ok]
  decide +kernel
def t65039 : CertTree := (.conflictDup 2 4 8 10)
theorem t65039_ok : checkTreeNode 12 85 10 [1,0,8,5,0,0,3,7,9,4,2] [] [] t65039 = true := by
  decide +kernel
def t65038 : CertTree := (.dual 9998 [(588,p 0x5cb4a05a4e2d262241481ca3162882),(294,p 0x5cb4a05a4e25261e394818a3122082),(1765,p 0xa1082)] [])
theorem t65038_ok : checkTreeNode 12 85 10 [1,0,8,5,0,9,3,7,0,4,2] [] [] t65038 = true := by
  decide +kernel
def t65037 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t65037_ok : checkTreeNode 12 85 10 [1,0,8,5,9,0,3,7,0,4,2] [] [] t65037 = true := by
  decide +kernel
def t65036 : CertTree := (.conflictDup 0 2 6 8)
theorem t65036_ok : checkTreeNode 12 85 10 [1,9,8,5,0,0,3,7,0,4,2] [] [] t65036 = true := by
  decide +kernel
def t65035 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t65035_ok : checkTreeNode 12 85 10 [1,0,8,5,0,0,3,7,0,4,2] [9] [] t65035 = true := by
  decide +kernel
def t65034 : CertTree := (.advance 6 8 t102940)
theorem t65034_ok : checkTreeNode 12 85 10 [1,8,0,5,0,0,3,7,0,4,2] [] [] t65034 = true := by
  dsimp only [t65034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102940_ok]
  decide +kernel
def t65033 : CertTree := (.conflictDup 6 8 8 10)
theorem t65033_ok : checkTreeNode 12 85 10 [1,0,0,5,0,7,3,9,8,4,2] [] [] t65033 = true := by
  decide +kernel
def t65032 : CertTree := (.conflictDup 3 5 8 11)
theorem t65032_ok : checkTreeNode 12 85 10 [1,0,0,5,9,7,3,0,8,4,2] [] [] t65032 = true := by
  decide +kernel
def t65031 : CertTree := (.conflictDup 2 4 8 11)
theorem t65031_ok : checkTreeNode 12 85 10 [1,0,9,5,0,7,3,0,8,4,2] [] [] t65031 = true := by
  decide +kernel
def t65030 : CertTree := (.conflictDup 0 2 5 7)
theorem t65030_ok : checkTreeNode 12 85 10 [1,9,0,5,0,7,3,0,8,4,2] [] [] t65030 = true := by
  decide +kernel
def t65029 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t65029_ok : checkTreeNode 12 85 10 [1,0,0,5,0,7,3,0,8,4,2] [9] [] t65029 = true := by
  decide +kernel
def t65028 : CertTree := (.conflictDup 4 6 8 11)
theorem t65028_ok : checkTreeNode 12 85 10 [1,0,0,5,8,7,3,0,9,4,2] [] [] t65028 = true := by
  decide +kernel
def t65027 : CertTree := (.dual 9996 [(208,p 0x172d2816938b49879a3082),(625,p 0x172d2816938b4987922082),(1667,p 0x38a1082)] [])
theorem t65027_ok : checkTreeNode 12 85 10 [1,0,0,5,8,7,3,9,0,4,2] [] [] t65027 = true := by
  decide +kernel
def t65026 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t65026_ok : checkTreeNode 12 85 10 [1,0,9,5,8,7,3,0,0,4,2] [] [] t65026 = true := by
  decide +kernel
def t65025 : CertTree := (.conflictDup 0 2 5 7)
theorem t65025_ok : checkTreeNode 12 85 10 [1,9,0,5,8,7,3,0,0,4,2] [] [] t65025 = true := by
  decide +kernel
def t65024 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t65024_ok : checkTreeNode 12 85 10 [1,0,0,5,8,7,3,0,0,4,2] [9] [] t65024 = true := by
  decide +kernel
def t65023 : CertTree := (.conflictDup 2 4 8 10)
theorem t65023_ok : checkTreeNode 12 85 10 [1,0,8,5,0,7,3,0,9,4,2] [] [] t65023 = true := by
  decide +kernel
def t65022 : CertTree := (.dual 9998 [(588,p 0x5cb4a05a4e2d262241481ca3162882),(294,p 0x5cb4a05a4e25261e394818a3122082),(1765,p 0xa1082)] [])
theorem t65022_ok : checkTreeNode 12 85 10 [1,0,8,5,0,7,3,9,0,4,2] [] [] t65022 = true := by
  decide +kernel
def t65021 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t65021_ok : checkTreeNode 12 85 10 [1,0,8,5,9,7,3,0,0,4,2] [] [] t65021 = true := by
  decide +kernel
def t65020 : CertTree := (.conflictDup 0 2 5 7)
theorem t65020_ok : checkTreeNode 12 85 10 [1,9,8,5,0,7,3,0,0,4,2] [] [] t65020 = true := by
  decide +kernel
def t65019 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t65019_ok : checkTreeNode 12 85 10 [1,0,8,5,0,7,3,0,0,4,2] [9] [] t65019 = true := by
  decide +kernel
def t65018 : CertTree := (.advance 5 7 t102939)
theorem t65018_ok : checkTreeNode 12 85 10 [1,8,0,5,0,7,3,0,0,4,2] [] [] t65018 = true := by
  dsimp only [t65018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102939_ok]
  decide +kernel
def t65017 : CertTree := (.conflictDup 4 6 8 11)
theorem t65017_ok : checkTreeNode 12 85 10 [1,0,0,5,7,8,3,0,9,4,2] [] [] t65017 = true := by
  decide +kernel
def t65016 : CertTree := (.conflictDup 3 5 6 8)
theorem t65016_ok : checkTreeNode 12 85 10 [1,0,0,5,7,8,3,9,0,4,2] [] [] t65016 = true := by
  decide +kernel
def t65015 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t65015_ok : checkTreeNode 12 85 10 [1,0,9,5,7,8,3,0,0,4,2] [] [] t65015 = true := by
  decide +kernel
def t65014 : CertTree := (.advance 0 2 t102938)
theorem t65014_ok : checkTreeNode 12 85 10 [1,9,0,5,7,8,3,0,0,4,2] [] [] t65014 = true := by
  dsimp only [t65014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102938_ok]
  decide +kernel
def t65013 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t65013_ok : checkTreeNode 12 85 10 [1,0,0,5,7,8,3,0,0,4,2] [9] [] t65013 = true := by
  decide +kernel
def t65012 : CertTree := (.branch false t102933 [(2,t102934),(5,t102935),(7,t102936),(8,t102937)])
theorem t65012_ok : checkTreeNode 12 85 10 [1,8,0,5,7,0,3,0,0,4,2] [] [] t65012 = true := by
  dsimp only [t65012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102933_ok,t102934_ok,t102935_ok,t102936_ok,t102937_ok]
  decide +kernel
def t34835 : CertTree := (.branch false t65041 [(2,t65042),(3,t65043),(5,t65044),(7,t65045),(8,t65046)])
theorem t34835_ok : checkTreeNode 12 85 9 [1,7,0,0,5,0,3,0,0,4,2] [] [] t34835 = true := by
  dsimp only [t34835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65041_ok,t65042_ok,t65043_ok,t65044_ok,t65045_ok,t65046_ok]
  decide +kernel
def t34834 : CertTree := (.conflictDup 6 8 8 10)
theorem t34834_ok : checkTreeNode 12 85 9 [1,0,0,5,0,0,3,8,7,4,2] [] [] t34834 = true := by
  decide +kernel
def t34833 : CertTree := (.conflictDup 5 7 8 10)
theorem t34833_ok : checkTreeNode 12 85 9 [1,0,0,5,0,8,3,0,7,4,2] [] [] t34833 = true := by
  decide +kernel
def t34832 : CertTree := (.conflictDup 3 5 8 11)
theorem t34832_ok : checkTreeNode 12 85 9 [1,0,0,5,8,0,3,0,7,4,2] [] [] t34832 = true := by
  decide +kernel
def t34831 : CertTree := (.conflictDup 2 4 8 11)
theorem t34831_ok : checkTreeNode 12 85 9 [1,0,8,5,0,0,3,0,7,4,2] [] [] t34831 = true := by
  decide +kernel
def t34830 : CertTree := (.advance 0 2 t65040)
theorem t34830_ok : checkTreeNode 12 85 9 [1,8,0,5,0,0,3,0,7,4,2] [] [] t34830 = true := by
  dsimp only [t34830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65040_ok]
  decide +kernel
def t34829 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t34829_ok : checkTreeNode 12 85 9 [1,0,0,5,0,0,3,0,7,4,2] [8] [] t34829 = true := by
  decide +kernel
def t34828 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t34828_ok : checkTreeNode 12 85 9 [1,0,0,5,0,0,3,7,8,4,2] [] [] t34828 = true := by
  decide +kernel
def t34827 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t34827_ok : checkTreeNode 12 85 9 [1,0,0,5,0,8,3,7,0,4,2] [] [] t34827 = true := by
  decide +kernel
def t34826 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t34826_ok : checkTreeNode 12 85 9 [1,0,0,5,8,0,3,7,0,4,2] [] [] t34826 = true := by
  decide +kernel
def t34825 : CertTree := (.branch false t65035 [(1,t65036),(4,t65037),(5,t65038),(8,t65039)])
theorem t34825_ok : checkTreeNode 12 85 9 [1,0,8,5,0,0,3,7,0,4,2] [] [] t34825 = true := by
  dsimp only [t34825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65035_ok,t65036_ok,t65037_ok,t65038_ok,t65039_ok]
  decide +kernel
def t34824 : CertTree := (.advance 0 2 t65034)
theorem t34824_ok : checkTreeNode 12 85 9 [1,8,0,5,0,0,3,7,0,4,2] [] [] t34824 = true := by
  dsimp only [t34824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65034_ok]
  decide +kernel
def t34823 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t34823_ok : checkTreeNode 12 85 9 [1,0,0,5,0,0,3,7,0,4,2] [8] [] t34823 = true := by
  decide +kernel
def t34822 : CertTree := (.branch false t65029 [(1,t65030),(2,t65031),(4,t65032),(7,t65033)])
theorem t34822_ok : checkTreeNode 12 85 9 [1,0,0,5,0,7,3,0,8,4,2] [] [] t34822 = true := by
  dsimp only [t34822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65029_ok,t65030_ok,t65031_ok,t65032_ok,t65033_ok]
  decide +kernel
def t34821 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t34821_ok : checkTreeNode 12 85 9 [1,0,0,5,0,7,3,8,0,4,2] [] [] t34821 = true := by
  decide +kernel
def t34820 : CertTree := (.branch false t65024 [(1,t65025),(2,t65026),(7,t65027),(8,t65028)])
theorem t34820_ok : checkTreeNode 12 85 9 [1,0,0,5,8,7,3,0,0,4,2] [] [] t34820 = true := by
  dsimp only [t34820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65024_ok,t65025_ok,t65026_ok,t65027_ok,t65028_ok]
  decide +kernel
def t34819 : CertTree := (.branch false t65019 [(1,t65020),(4,t65021),(7,t65022),(8,t65023)])
theorem t34819_ok : checkTreeNode 12 85 9 [1,0,8,5,0,7,3,0,0,4,2] [] [] t34819 = true := by
  dsimp only [t34819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65019_ok,t65020_ok,t65021_ok,t65022_ok,t65023_ok]
  decide +kernel
def t34818 : CertTree := (.advance 0 2 t65018)
theorem t34818_ok : checkTreeNode 12 85 9 [1,8,0,5,0,7,3,0,0,4,2] [] [] t34818 = true := by
  dsimp only [t34818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65018_ok]
  decide +kernel
def t34817 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t34817_ok : checkTreeNode 12 85 9 [1,0,0,5,0,7,3,0,0,4,2] [8] [] t34817 = true := by
  decide +kernel
def t34816 : CertTree := (.conflictDup 3 5 8 10)
theorem t34816_ok : checkTreeNode 12 85 9 [1,0,0,5,7,0,3,0,8,4,2] [] [] t34816 = true := by
  decide +kernel
def t34815 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t34815_ok : checkTreeNode 12 85 9 [1,0,0,5,7,0,3,8,0,4,2] [] [] t34815 = true := by
  decide +kernel
def t34814 : CertTree := (.branch false t65013 [(1,t65014),(2,t65015),(7,t65016),(8,t65017)])
theorem t34814_ok : checkTreeNode 12 85 9 [1,0,0,5,7,8,3,0,0,4,2] [] [] t34814 = true := by
  dsimp only [t34814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65013_ok,t65014_ok,t65015_ok,t65016_ok,t65017_ok]
  decide +kernel
def t34813 : CertTree := (.dual 9999 [(333,p 0xbae5a0e44831439881cc3162882),(334,p 0xbae5a0e44731439881cc3162882),(333,p 0xbae5a0e447314398818c3162882),(333,p 0x2e890838f18c5122082)] [])
theorem t34813_ok : checkTreeNode 12 85 9 [1,0,8,5,7,0,3,0,0,4,2] [] [] t34813 = true := by
  decide +kernel
def t34812 : CertTree := (.advance 0 2 t65012)
theorem t34812_ok : checkTreeNode 12 85 9 [1,8,0,5,7,0,3,0,0,4,2] [] [] t34812 = true := by
  dsimp only [t34812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65012_ok]
  decide +kernel
def t34811 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t34811_ok : checkTreeNode 12 85 9 [1,0,0,5,7,0,3,0,0,4,2] [8] [] t34811 = true := by
  decide +kernel
def t17629 : CertTree := (.advance 0 2 t34835)
theorem t17629_ok : checkTreeNode 12 85 8 [1,7,0,0,5,0,3,0,0,4,2] [] [] t17629 = true := by
  dsimp only [t17629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34835_ok]
  decide +kernel
def t17628 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t17628_ok : checkTreeNode 12 85 8 [1,0,0,0,5,0,3,0,0,4,2] [7] [] t17628 = true := by
  decide +kernel
def t17627 : CertTree := (.branch false t34829 [(1,t34830),(2,t34831),(4,t34832),(5,t34833),(7,t34834)])
theorem t17627_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,3,0,7,4,2] [] [] t17627 = true := by
  dsimp only [t17627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34829_ok,t34830_ok,t34831_ok,t34832_ok,t34833_ok,t34834_ok]
  decide +kernel
def t17626 : CertTree := (.branch false t34823 [(1,t34824),(2,t34825),(4,t34826),(5,t34827),(8,t34828)])
theorem t17626_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,3,7,0,4,2] [] [] t17626 = true := by
  dsimp only [t17626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34823_ok,t34824_ok,t34825_ok,t34826_ok,t34827_ok,t34828_ok]
  decide +kernel
def t17625 : CertTree := (.branch false t34817 [(1,t34818),(2,t34819),(4,t34820),(7,t34821),(8,t34822)])
theorem t17625_ok : checkTreeNode 12 85 8 [1,0,0,5,0,7,3,0,0,4,2] [] [] t17625 = true := by
  dsimp only [t17625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34817_ok,t34818_ok,t34819_ok,t34820_ok,t34821_ok,t34822_ok]
  decide +kernel
def t17624 : CertTree := (.branch false t34811 [(1,t34812),(2,t34813),(5,t34814),(7,t34815),(8,t34816)])
theorem t17624_ok : checkTreeNode 12 85 8 [1,0,0,5,7,0,3,0,0,4,2] [] [] t17624 = true := by
  dsimp only [t17624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34811_ok,t34812_ok,t34813_ok,t34814_ok,t34815_ok,t34816_ok]
  decide +kernel
end Pure12L85
