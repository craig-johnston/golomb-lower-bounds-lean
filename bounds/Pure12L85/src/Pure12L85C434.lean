import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208161 : CertTree := (.conflictDup 3 5 8 11)
theorem t208161_ok : checkTreeNode 12 85 16 [1,2,8,15,6,14,4,13,9,7,5] [] [] t208161 = true := by
  decide +kernel
def t208160 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t208160_ok : checkTreeNode 12 85 16 [1,2,8,0,6,14,4,13,9,7,5] [15] [] t208160 = true := by
  decide +kernel
def t201654 : CertTree := (.branch false t208160 [(3,t208161)])
theorem t201654_ok : checkTreeNode 12 85 15 [1,2,8,0,6,14,4,13,9,7,5] [] [] t201654 = true := by
  dsimp only [t201654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208160_ok,t208161_ok]
  decide +kernel
def t201653 : CertTree := (.conflictDup 2 4 7 9)
theorem t201653_ok : checkTreeNode 12 85 15 [1,2,8,14,6,0,4,13,9,7,5] [] [] t201653 = true := by
  decide +kernel
def t201652 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t201652_ok : checkTreeNode 12 85 15 [1,2,8,0,6,0,4,13,9,7,5] [14] [] t201652 = true := by
  decide +kernel
def t201651 : CertTree := (.conflictDup 4 7 7 9)
theorem t201651_ok : checkTreeNode 12 85 15 [1,2,8,0,6,13,4,14,9,7,5] [] [] t201651 = true := by
  decide +kernel
def t201650 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t201650_ok : checkTreeNode 12 85 15 [1,2,8,14,6,13,4,0,9,7,5] [] [] t201650 = true := by
  decide +kernel
def t201649 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t201649_ok : checkTreeNode 12 85 15 [1,2,8,0,6,13,4,0,9,7,5] [14] [] t201649 = true := by
  decide +kernel
def t186628 : CertTree := (.conflictDup 3 7 7 10)
theorem t186628_ok : checkTreeNode 12 85 14 [1,2,0,11,8,6,4,13,9,7,5] [] [] t186628 = true := by
  decide +kernel
def t186627 : CertTree := (.conflictDup 0 3 8 10)
theorem t186627_ok : checkTreeNode 12 85 14 [1,2,13,11,8,6,4,0,9,7,5] [] [] t186627 = true := by
  decide +kernel
def t186626 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186626_ok : checkTreeNode 12 85 14 [1,2,0,11,8,6,4,0,9,7,5] [13] [] t186626 = true := by
  decide +kernel
def t186625 : CertTree := (.branch false t201652 [(3,t201653),(5,t201654)])
theorem t186625_ok : checkTreeNode 12 85 14 [1,2,8,0,6,0,4,13,9,7,5] [] [] t186625 = true := by
  dsimp only [t186625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201652_ok,t201653_ok,t201654_ok]
  decide +kernel
def t186624 : CertTree := (.branch false t201649 [(3,t201650),(7,t201651)])
theorem t186624_ok : checkTreeNode 12 85 14 [1,2,8,0,6,13,4,0,9,7,5] [] [] t186624 = true := by
  dsimp only [t186624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201649_ok,t201650_ok,t201651_ok]
  decide +kernel
def t186623 : CertTree := (.conflictDup 2 4 8 11)
theorem t186623_ok : checkTreeNode 12 85 14 [1,2,8,13,6,0,4,0,9,7,5] [] [] t186623 = true := by
  decide +kernel
def t186622 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t186622_ok : checkTreeNode 12 85 14 [1,2,8,0,6,0,4,0,9,7,5] [13] [] t186622 = true := by
  decide +kernel
def t157800 : CertTree := (.branch false t186626 [(2,t186627),(7,t186628)])
theorem t157800_ok : checkTreeNode 12 85 13 [1,2,0,11,8,6,4,0,9,7,5] [] [] t157800 = true := by
  dsimp only [t157800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186626_ok,t186627_ok,t186628_ok]
  decide +kernel
def t157799 : CertTree := (.branch false t186622 [(3,t186623),(5,t186624),(7,t186625)])
theorem t157799_ok : checkTreeNode 12 85 13 [1,2,8,0,6,0,4,0,9,7,5] [] [] t157799 = true := by
  dsimp only [t157799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186622_ok,t186623_ok,t186624_ok,t186625_ok]
  decide +kernel
def t157798 : CertTree := (.conflictDup 6 8 8 10)
theorem t157798_ok : checkTreeNode 12 85 13 [1,2,8,0,6,0,4,12,7,9,5] [] [] t157798 = true := by
  decide +kernel
def t157797 : CertTree := (.conflictDup 5 7 8 10)
theorem t157797_ok : checkTreeNode 12 85 13 [1,2,8,0,6,12,4,0,7,9,5] [] [] t157797 = true := by
  decide +kernel
def t157796 : CertTree := (.dual 20 [(1,p 0x5ca41c89062873103186),(1,p 0x2e4a0e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t157796_ok : checkTreeNode 12 85 13 [1,2,8,12,6,0,4,0,7,9,5] [] [] t157796 = true := by
  decide +kernel
def t157795 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t157795_ok : checkTreeNode 12 85 13 [1,2,8,0,6,0,4,0,7,9,5] [12] [] t157795 = true := by
  decide +kernel
def t117962 : CertTree := (.conflictDup 6 8 8 10)
theorem t117962_ok : checkTreeNode 12 85 12 [1,2,0,9,0,6,4,11,8,7,5] [] [] t117962 = true := by
  decide +kernel
def t117961 : CertTree := (.conflictDup 3 5 8 11)
theorem t117961_ok : checkTreeNode 12 85 12 [1,2,0,9,11,6,4,0,8,7,5] [] [] t117961 = true := by
  decide +kernel
def t117960 : CertTree := (.conflictDup 2 4 8 11)
theorem t117960_ok : checkTreeNode 12 85 12 [1,2,11,9,0,6,4,0,8,7,5] [] [] t117960 = true := by
  decide +kernel
def t117959 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t117959_ok : checkTreeNode 12 85 12 [1,2,0,9,0,6,4,0,8,7,5] [11] [] t117959 = true := by
  decide +kernel
def t117958 : CertTree := (.conflictDup 5 8 8 11)
theorem t117958_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,4,11,9,7,5] [] [] t117958 = true := by
  decide +kernel
def t117957 : CertTree := (.advance 9 11 t157800)
theorem t117957_ok : checkTreeNode 12 85 12 [1,2,0,11,8,6,4,0,9,7,5] [] [] t117957 = true := by
  dsimp only [t117957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157800_ok]
  decide +kernel
def t117956 : CertTree := (.conflictDup 0 3 4 6)
theorem t117956_ok : checkTreeNode 12 85 12 [1,2,11,0,8,6,4,0,9,7,5] [] [] t117956 = true := by
  decide +kernel
def t117955 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t117955_ok : checkTreeNode 12 85 12 [1,2,0,0,8,6,4,0,9,7,5] [11] [] t117955 = true := by
  decide +kernel
def t117954 : CertTree := (.conflictDup 5 8 8 11)
theorem t117954_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,4,11,9,7,5] [] [] t117954 = true := by
  decide +kernel
def t117953 : CertTree := (.conflictDup 4 7 8 11)
theorem t117953_ok : checkTreeNode 12 85 12 [1,2,0,8,11,6,4,0,9,7,5] [] [] t117953 = true := by
  decide +kernel
def t117952 : CertTree := (.conflictDup 1 4 8 11)
theorem t117952_ok : checkTreeNode 12 85 12 [1,2,11,8,0,6,4,0,9,7,5] [] [] t117952 = true := by
  decide +kernel
def t117951 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t117951_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,4,0,9,7,5] [11] [] t117951 = true := by
  decide +kernel
def t117950 : CertTree := (.dual 9999 [(145,p 0x2641483c718838c2),(869,p 0x1e394824418820c2),(435,p 0x1e314824418820c2)] [])
theorem t117950_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,4,9,11,7,5] [] [] t117950 = true := by
  decide +kernel
def t117949 : CertTree := (.conflictDup 3 5 5 8)
theorem t117949_ok : checkTreeNode 12 85 12 [1,2,0,8,11,6,4,9,0,7,5] [] [] t117949 = true := by
  decide +kernel
def t117948 : CertTree := (.conflictDup 1 3 6 8)
theorem t117948_ok : checkTreeNode 12 85 12 [1,2,11,8,0,6,4,9,0,7,5] [] [] t117948 = true := by
  decide +kernel
def t117947 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t117947_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,4,9,0,7,5] [11] [] t117947 = true := by
  decide +kernel
def t117946 : CertTree := (.conflictDup 6 8 8 10)
theorem t117946_ok : checkTreeNode 12 85 12 [1,2,0,9,0,6,4,11,7,8,5] [] [] t117946 = true := by
  decide +kernel
def t117945 : CertTree := (.conflictDup 3 5 8 11)
theorem t117945_ok : checkTreeNode 12 85 12 [1,2,0,9,11,6,4,0,7,8,5] [] [] t117945 = true := by
  decide +kernel
def t117944 : CertTree := (.conflictDup 1 3 9 11)
theorem t117944_ok : checkTreeNode 12 85 12 [1,2,11,9,0,6,4,0,7,8,5] [] [] t117944 = true := by
  decide +kernel
def t117943 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t117943_ok : checkTreeNode 12 85 12 [1,2,0,9,0,6,4,0,7,8,5] [11] [] t117943 = true := by
  decide +kernel
def t117942 : CertTree := (.conflictDup 5 8 8 11)
theorem t117942_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,4,11,7,9,5] [] [] t117942 = true := by
  decide +kernel
def t117941 : CertTree := (.conflictDup 4 7 8 11)
theorem t117941_ok : checkTreeNode 12 85 12 [1,2,0,8,11,6,4,0,7,9,5] [] [] t117941 = true := by
  decide +kernel
def t117940 : CertTree := (.conflictDup 0 3 9 11)
theorem t117940_ok : checkTreeNode 12 85 12 [1,2,11,8,0,6,4,0,7,9,5] [] [] t117940 = true := by
  decide +kernel
def t117939 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t117939_ok : checkTreeNode 12 85 12 [1,2,0,8,0,6,4,0,7,9,5] [11] [] t117939 = true := by
  decide +kernel
def t117938 : CertTree := (.dual 9999 [(145,p 0x2641483c718838c2),(869,p 0x1e394824418820c2),(435,p 0x1e314824418820c2)] [])
theorem t117938_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,4,11,9,8,5] [] [] t117938 = true := by
  decide +kernel
def t117937 : CertTree := (.conflictDup 4 6 8 10)
theorem t117937_ok : checkTreeNode 12 85 12 [1,2,0,7,11,6,4,0,9,8,5] [] [] t117937 = true := by
  decide +kernel
def t117936 : CertTree := (.conflictDup 1 3 9 11)
theorem t117936_ok : checkTreeNode 12 85 12 [1,2,11,7,0,6,4,0,9,8,5] [] [] t117936 = true := by
  decide +kernel
def t117935 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t117935_ok : checkTreeNode 12 85 12 [1,2,0,7,0,6,4,0,9,8,5] [11] [] t117935 = true := by
  decide +kernel
def t117934 : CertTree := (.conflictDup 4 6 6 8)
theorem t117934_ok : checkTreeNode 12 85 12 [1,2,0,8,6,9,4,11,10,7,5] [] [] t117934 = true := by
  decide +kernel
def t117933 : CertTree := (.conflictDup 0 4 8 11)
theorem t117933_ok : checkTreeNode 12 85 12 [1,2,11,8,6,9,4,0,10,7,5] [] [] t117933 = true := by
  decide +kernel
def t117932 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t117932_ok : checkTreeNode 12 85 12 [1,2,0,8,6,9,4,0,10,7,5] [11] [] t117932 = true := by
  decide +kernel
def t117931 : CertTree := (.advance 9 11 t157799)
theorem t117931_ok : checkTreeNode 12 85 12 [1,2,8,0,6,0,4,0,9,7,5] [] [] t117931 = true := by
  dsimp only [t117931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157799_ok]
  decide +kernel
def t117930 : CertTree := (.branch false t157795 [(3,t157796),(5,t157797),(7,t157798)])
theorem t117930_ok : checkTreeNode 12 85 12 [1,2,8,0,6,0,4,0,7,9,5] [] [] t117930 = true := by
  dsimp only [t117930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157795_ok,t157796_ok,t157797_ok,t157798_ok]
  decide +kernel
def t80021 : CertTree := (.branch false t117959 [(2,t117960),(4,t117961),(7,t117962)])
theorem t80021_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,4,0,8,7,5] [] [] t80021 = true := by
  dsimp only [t80021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117959_ok,t117960_ok,t117961_ok,t117962_ok]
  decide +kernel
def t80020 : CertTree := (.branch false t117955 [(2,t117956),(3,t117957),(7,t117958)])
theorem t80020_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,4,0,9,7,5] [] [] t80020 = true := by
  dsimp only [t80020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117955_ok,t117956_ok,t117957_ok,t117958_ok]
  decide +kernel
def t80019 : CertTree := (.branch false t117951 [(2,t117952),(4,t117953),(7,t117954)])
theorem t80019_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,4,0,9,7,5] [] [] t80019 = true := by
  dsimp only [t80019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117951_ok,t117952_ok,t117953_ok,t117954_ok]
  decide +kernel
def t80018 : CertTree := (.branch false t117947 [(2,t117948),(4,t117949),(8,t117950)])
theorem t80018_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,4,9,0,7,5] [] [] t80018 = true := by
  dsimp only [t80018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117947_ok,t117948_ok,t117949_ok,t117950_ok]
  decide +kernel
def t80017 : CertTree := (.branch false t117943 [(2,t117944),(4,t117945),(7,t117946)])
theorem t80017_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,4,0,7,8,5] [] [] t80017 = true := by
  dsimp only [t80017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117943_ok,t117944_ok,t117945_ok,t117946_ok]
  decide +kernel
def t80016 : CertTree := (.branch false t117939 [(2,t117940),(4,t117941),(7,t117942)])
theorem t80016_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,4,0,7,9,5] [] [] t80016 = true := by
  dsimp only [t80016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117939_ok,t117940_ok,t117941_ok,t117942_ok]
  decide +kernel
def t80015 : CertTree := (.branch false t117935 [(2,t117936),(4,t117937),(7,t117938)])
theorem t80015_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,4,0,9,8,5] [] [] t80015 = true := by
  dsimp only [t80015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117935_ok,t117936_ok,t117937_ok,t117938_ok]
  decide +kernel
def t80014 : CertTree := (.conflictDup 3 5 6 8)
theorem t80014_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,4,10,9,7,5] [] [] t80014 = true := by
  decide +kernel
def t80013 : CertTree := (.conflictDup 4 6 8 10)
theorem t80013_ok : checkTreeNode 12 85 11 [1,2,0,8,6,10,4,0,9,7,5] [] [] t80013 = true := by
  decide +kernel
def t80012 : CertTree := (.conflictDup 1 3 9 11)
theorem t80012_ok : checkTreeNode 12 85 11 [1,2,10,8,6,0,4,0,9,7,5] [] [] t80012 = true := by
  decide +kernel
def t80011 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t80011_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,4,0,9,7,5] [10] [] t80011 = true := by
  decide +kernel
def t80010 : CertTree := (.branch false t117932 [(2,t117933),(7,t117934)])
theorem t80010_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,4,0,10,7,5] [] [] t80010 = true := by
  dsimp only [t80010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117932_ok,t117933_ok,t117934_ok]
  decide +kernel
def t80009 : CertTree := (.conflictDup 3 5 6 8)
theorem t80009_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,4,10,0,7,5] [] [] t80009 = true := by
  decide +kernel
def t80008 : CertTree := (.conflictDup 1 3 9 11)
theorem t80008_ok : checkTreeNode 12 85 11 [1,2,10,8,6,9,4,0,0,7,5] [] [] t80008 = true := by
  decide +kernel
def t80007 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t80007_ok : checkTreeNode 12 85 11 [1,2,0,8,6,9,4,0,0,7,5] [10] [] t80007 = true := by
  decide +kernel
def t80006 : CertTree := (.advance 0 3 t117931)
theorem t80006_ok : checkTreeNode 12 85 11 [1,2,8,0,6,0,4,0,9,7,5] [] [] t80006 = true := by
  dsimp only [t80006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117931_ok]
  decide +kernel
def t80005 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t80005_ok : checkTreeNode 12 85 11 [1,2,9,0,6,0,4,10,7,8,5] [] [] t80005 = true := by
  decide +kernel
def t80004 : CertTree := (.conflictDup 4 7 8 11)
theorem t80004_ok : checkTreeNode 12 85 11 [1,2,9,0,6,10,4,0,7,8,5] [] [] t80004 = true := by
  decide +kernel
def t80003 : CertTree := (.dual 10000 [(476,p 0x2e4a0e3c73143188),(476,p 0x1725071e398a),(1429,p 0x1321071e398a)] [])
theorem t80003_ok : checkTreeNode 12 85 11 [1,2,9,10,6,0,4,0,7,8,5] [] [] t80003 = true := by
  decide +kernel
def t80002 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t80002_ok : checkTreeNode 12 85 11 [1,2,9,0,6,0,4,0,7,8,5] [10] [] t80002 = true := by
  decide +kernel
def t80001 : CertTree := (.advance 0 3 t117930)
theorem t80001_ok : checkTreeNode 12 85 11 [1,2,8,0,6,0,4,0,7,9,5] [] [] t80001 = true := by
  dsimp only [t80001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117930_ok]
  decide +kernel
def t44176 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t44176_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,4,9,8,7,5] [] [] t44176 = true := by
  decide +kernel
def t44175 : CertTree := (.conflictDup 4 6 8 10)
theorem t44175_ok : checkTreeNode 12 85 10 [1,2,0,0,9,6,4,0,8,7,5] [] [] t44175 = true := by
  decide +kernel
def t44174 : CertTree := (.advance 5 7 t80021)
theorem t44174_ok : checkTreeNode 12 85 10 [1,2,0,9,0,6,4,0,8,7,5] [] [] t44174 = true := by
  dsimp only [t44174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80021_ok]
  decide +kernel
def t44173 : CertTree := (.conflictDup 0 3 9 11)
theorem t44173_ok : checkTreeNode 12 85 10 [1,2,9,0,0,6,4,0,8,7,5] [] [] t44173 = true := by
  decide +kernel
def t44172 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t44172_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,4,0,8,7,5] [9] [] t44172 = true := by
  decide +kernel
def t44171 : CertTree := (.advance 5 7 t80020)
theorem t44171_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,4,0,9,7,5] [] [] t44171 = true := by
  dsimp only [t44171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80020_ok]
  decide +kernel
def t44170 : CertTree := (.dual 5001 [(76,p 0x5cb4a05a4e2d261492913c718838c2),(227,p 0x5cb4a05a4e29261292912c518828c2),(606,p 0x14948b1c318818c2)] [])
theorem t44170_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,4,9,0,7,5] [] [] t44170 = true := by
  decide +kernel
def t44169 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t44169_ok : checkTreeNode 12 85 10 [1,2,0,9,8,6,4,0,0,7,5] [] [] t44169 = true := by
  decide +kernel
def t44168 : CertTree := (.conflictDup 0 3 9 11)
theorem t44168_ok : checkTreeNode 12 85 10 [1,2,9,0,8,6,4,0,0,7,5] [] [] t44168 = true := by
  decide +kernel
def t44167 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t44167_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,4,0,0,7,5] [9] [] t44167 = true := by
  decide +kernel
def t44166 : CertTree := (.advance 5 7 t80019)
theorem t44166_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,4,0,9,7,5] [] [] t44166 = true := by
  dsimp only [t44166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80019_ok]
  decide +kernel
def t44165 : CertTree := (.advance 5 7 t80018)
theorem t44165_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,4,9,0,7,5] [] [] t44165 = true := by
  dsimp only [t44165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80018_ok]
  decide +kernel
def t44164 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t44164_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,4,0,0,7,5] [] [] t44164 = true := by
  decide +kernel
def t44163 : CertTree := (.conflictDup 0 3 9 11)
theorem t44163_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,4,0,0,7,5] [] [] t44163 = true := by
  decide +kernel
def t44162 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t44162_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,4,0,0,7,5] [9] [] t44162 = true := by
  decide +kernel
def t44161 : CertTree := (.conflictDup 6 8 9 11)
theorem t44161_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,4,9,7,8,5] [] [] t44161 = true := by
  decide +kernel
def t44160 : CertTree := (.conflictDup 4 6 8 10)
theorem t44160_ok : checkTreeNode 12 85 10 [1,2,0,0,9,6,4,0,7,8,5] [] [] t44160 = true := by
  decide +kernel
def t44159 : CertTree := (.advance 5 7 t80017)
theorem t44159_ok : checkTreeNode 12 85 10 [1,2,0,9,0,6,4,0,7,8,5] [] [] t44159 = true := by
  dsimp only [t44159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80017_ok]
  decide +kernel
def t44158 : CertTree := (.dual 10000 [(909,p 0x2e4a0e25061e68841842082102),(2727,p 0x21081a2108),(1819,p 0x2108)] [])
theorem t44158_ok : checkTreeNode 12 85 10 [1,2,9,0,0,6,4,0,7,8,5] [] [] t44158 = true := by
  decide +kernel
def t44157 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t44157_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,4,0,7,8,5] [9] [] t44157 = true := by
  decide +kernel
def t44156 : CertTree := (.conflictDup 4 6 9 11)
theorem t44156_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,4,0,7,9,5] [] [] t44156 = true := by
  decide +kernel
def t44155 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t44155_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,4,9,7,0,5] [] [] t44155 = true := by
  decide +kernel
def t44154 : CertTree := (.dual 42 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb524b948389418420a34618830c2)] [])
theorem t44154_ok : checkTreeNode 12 85 10 [1,2,0,9,8,6,4,0,7,0,5] [] [] t44154 = true := by
  decide +kernel
def t44153 : CertTree := (.dual 9998 [(769,p 0xb96a4972d0712830941478c41862083102),(769,p 0xa5284210),(3077,p 0x5294)] [])
theorem t44153_ok : checkTreeNode 12 85 10 [1,2,9,0,8,6,4,0,7,0,5] [] [] t44153 = true := by
  decide +kernel
def t44152 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t44152_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,4,0,7,0,5] [9] [] t44152 = true := by
  decide +kernel
def t44151 : CertTree := (.advance 5 7 t80016)
theorem t44151_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,4,0,7,9,5] [] [] t44151 = true := by
  dsimp only [t44151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80016_ok]
  decide +kernel
def t44150 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t44150_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,4,9,7,0,5] [] [] t44150 = true := by
  decide +kernel
def t44149 : CertTree := (.dual 42 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb524b948389418420a34618830c2)] [])
theorem t44149_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,4,0,7,0,5] [] [] t44149 = true := by
  decide +kernel
def t44148 : CertTree := (.dual 10005 [(149,p 0xb96a4972d071683131ca40e51872883942),(544,p 0x172d4926420e21061e3148),(1386,p 0x5cb5249908388418394a),(198,p 0xb96a488420394a)] [])
theorem t44148_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,4,0,7,0,5] [] [] t44148 = true := by
  decide +kernel
def t44147 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t44147_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,4,0,7,0,5] [9] [] t44147 = true := by
  decide +kernel
def t44146 : CertTree := (.advance 5 7 t80015)
theorem t44146_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,4,0,9,8,5] [] [] t44146 = true := by
  dsimp only [t44146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80015_ok]
  decide +kernel
def t44145 : CertTree := (.conflictDup 6 8 9 11)
theorem t44145_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,4,9,0,8,5] [] [] t44145 = true := by
  decide +kernel
def t44144 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t44144_ok : checkTreeNode 12 85 10 [1,2,0,7,9,6,4,0,0,8,5] [] [] t44144 = true := by
  decide +kernel
def t44143 : CertTree := (.dual 10003 [(93,p 0xbae4a0e2506223148),(1388,p 0xba6420e21061e3148),(834,p 0x2e9908388418394a),(278,p 0x264210)] [])
theorem t44143_ok : checkTreeNode 12 85 10 [1,2,9,7,0,6,4,0,0,8,5] [] [] t44143 = true := by
  decide +kernel
def t44142 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t44142_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,4,0,0,8,5] [9] [] t44142 = true := by
  decide +kernel
def t44141 : CertTree := (.dual 9999 [(333,p 0x992628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x78e628b1c318818c2)] [])
theorem t44141_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,4,9,8,7,5] [] [] t44141 = true := by
  decide +kernel
def t44140 : CertTree := (.conflictDup 4 6 8 10)
theorem t44140_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,4,0,8,7,5] [] [] t44140 = true := by
  decide +kernel
def t44139 : CertTree := (.conflictDup 3 5 8 10)
theorem t44139_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,4,0,8,7,5] [] [] t44139 = true := by
  decide +kernel
def t44138 : CertTree := (.conflictDup 0 3 9 11)
theorem t44138_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,4,0,8,7,5] [] [] t44138 = true := by
  decide +kernel
def t44137 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44137_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,4,0,8,7,5] [9] [] t44137 = true := by
  decide +kernel
def t44136 : CertTree := (.branch false t80011 [(2,t80012),(5,t80013),(7,t80014)])
theorem t44136_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,4,0,9,7,5] [] [] t44136 = true := by
  dsimp only [t44136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80011_ok,t80012_ok,t80013_ok,t80014_ok]
  decide +kernel
def t44135 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44135_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,4,9,0,7,5] [] [] t44135 = true := by
  decide +kernel
def t44134 : CertTree := (.branch false t80007 [(2,t80008),(7,t80009),(8,t80010)])
theorem t44134_ok : checkTreeNode 12 85 10 [1,2,0,8,6,9,4,0,0,7,5] [] [] t44134 = true := by
  dsimp only [t44134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80007_ok,t80008_ok,t80009_ok,t80010_ok]
  decide +kernel
def t44133 : CertTree := (.conflictDup 0 3 9 11)
theorem t44133_ok : checkTreeNode 12 85 10 [1,2,9,8,6,0,4,0,0,7,5] [] [] t44133 = true := by
  decide +kernel
def t44132 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t44132_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,4,0,0,7,5] [9] [] t44132 = true := by
  decide +kernel
def t44131 : CertTree := (.advance 1 3 t80006)
theorem t44131_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,4,0,9,7,5] [] [] t44131 = true := by
  dsimp only [t44131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80006_ok]
  decide +kernel
def t44130 : CertTree := (.dual 10003 [(1053,p 0x5cb4a0524e44831468a41852082902),(526,p 0x4a523c63142108),(1053,p 0x94a4318c)] [])
theorem t44130_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,4,9,0,7,5] [] [] t44130 = true := by
  decide +kernel
def t44129 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t44129_ok : checkTreeNode 12 85 10 [1,2,8,0,6,9,4,0,0,7,5] [] [] t44129 = true := by
  decide +kernel
def t44128 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t44128_ok : checkTreeNode 12 85 10 [1,2,8,9,6,0,4,0,0,7,5] [] [] t44128 = true := by
  decide +kernel
def t44127 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t44127_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,4,0,0,7,5] [9] [] t44127 = true := by
  decide +kernel
def t44126 : CertTree := (.conflictDup 6 8 9 11)
theorem t44126_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,4,9,7,8,5] [] [] t44126 = true := by
  decide +kernel
def t44125 : CertTree := (.conflictDup 5 7 9 11)
theorem t44125_ok : checkTreeNode 12 85 10 [1,2,0,0,6,9,4,0,7,8,5] [] [] t44125 = true := by
  decide +kernel
def t44124 : CertTree := (.conflictDup 3 5 8 10)
theorem t44124_ok : checkTreeNode 12 85 10 [1,2,0,9,6,0,4,0,7,8,5] [] [] t44124 = true := by
  decide +kernel
def t44123 : CertTree := (.branch false t80002 [(3,t80003),(5,t80004),(7,t80005)])
theorem t44123_ok : checkTreeNode 12 85 10 [1,2,9,0,6,0,4,0,7,8,5] [] [] t44123 = true := by
  dsimp only [t44123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80002_ok,t80003_ok,t80004_ok,t80005_ok]
  decide +kernel
def t44122 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t44122_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,4,0,7,8,5] [9] [] t44122 = true := by
  decide +kernel
def t44121 : CertTree := (.conflictDup 4 6 9 11)
theorem t44121_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,4,0,7,9,5] [] [] t44121 = true := by
  decide +kernel
def t44120 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t44120_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,4,9,7,0,5] [] [] t44120 = true := by
  decide +kernel
def t44119 : CertTree := (.dual 42 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb524b948389418420a34618830c2)] [])
theorem t44119_ok : checkTreeNode 12 85 10 [1,2,0,9,6,8,4,0,7,0,5] [] [] t44119 = true := by
  decide +kernel
def t44118 : CertTree := (.conflictDup 0 3 5 7)
theorem t44118_ok : checkTreeNode 12 85 10 [1,2,9,0,6,8,4,0,7,0,5] [] [] t44118 = true := by
  decide +kernel
def t44117 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t44117_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,4,0,7,0,5] [9] [] t44117 = true := by
  decide +kernel
def t44116 : CertTree := (.conflictDup 3 5 9 11)
theorem t44116_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,4,0,7,9,5] [] [] t44116 = true := by
  decide +kernel
def t44115 : CertTree := (.dual 9998 [(109,p 0xb96a48b5205a8e548314398834518828c2),(656,p 0xb96a48b5205a8e4c8314398834518828c2),(109,p 0xb96a48b5205a8e4c831431882c418820c2),(55,p 0x5cb5245a9044731431882c418820c2),(109,p 0x2e5a922d4822398a24418820c2),(164,p 0xb528418c1c318818c2)] [])
theorem t44115_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,4,9,7,0,5] [] [] t44115 = true := by
  decide +kernel
def t44114 : CertTree := (.dual 42 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb524b948389418420a34618830c2)] [])
theorem t44114_ok : checkTreeNode 12 85 10 [1,2,0,8,6,9,4,0,7,0,5] [] [] t44114 = true := by
  decide +kernel
def t44113 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t44113_ok : checkTreeNode 12 85 10 [1,2,9,8,6,0,4,0,7,0,5] [] [] t44113 = true := by
  decide +kernel
def t44112 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t44112_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,4,0,7,0,5] [9] [] t44112 = true := by
  decide +kernel
def t44111 : CertTree := (.advance 1 3 t80001)
theorem t44111_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,4,0,7,9,5] [] [] t44111 = true := by
  dsimp only [t44111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80001_ok]
  decide +kernel
def t44110 : CertTree := (.dual 20 [(2,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0x2e5a923c63142908)] [])
theorem t44110_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,4,9,7,0,5] [] [] t44110 = true := by
  decide +kernel
def t44109 : CertTree := (.dual 9998 [(769,p 0xb96a4972d0712830941478c41862083102),(769,p 0xa5284210),(3077,p 0x5294)] [])
theorem t44109_ok : checkTreeNode 12 85 10 [1,2,8,0,6,9,4,0,7,0,5] [] [] t44109 = true := by
  decide +kernel
def t44108 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t44108_ok : checkTreeNode 12 85 10 [1,2,8,9,6,0,4,0,7,0,5] [] [] t44108 = true := by
  decide +kernel
def t44107 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t44107_ok : checkTreeNode 12 85 10 [1,2,8,0,6,0,4,0,7,0,5] [9] [] t44107 = true := by
  decide +kernel
def t22340 : CertTree := (.branch false t44172 [(2,t44173),(3,t44174),(4,t44175),(7,t44176)])
theorem t22340_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,4,0,8,7,5] [] [] t22340 = true := by
  dsimp only [t22340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44172_ok,t44173_ok,t44174_ok,t44175_ok,t44176_ok]
  decide +kernel
def t22339 : CertTree := (.conflictDup 6 8 9 11)
theorem t22339_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,4,8,0,7,5] [] [] t22339 = true := by
  decide +kernel
def t22338 : CertTree := (.branch false t44167 [(2,t44168),(3,t44169),(7,t44170),(8,t44171)])
theorem t22338_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,4,0,0,7,5] [] [] t22338 = true := by
  dsimp only [t22338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44167_ok,t44168_ok,t44169_ok,t44170_ok,t44171_ok]
  decide +kernel
def t22337 : CertTree := (.branch false t44162 [(2,t44163),(4,t44164),(7,t44165),(8,t44166)])
theorem t22337_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,4,0,0,7,5] [] [] t22337 = true := by
  dsimp only [t22337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44162_ok,t44163_ok,t44164_ok,t44165_ok,t44166_ok]
  decide +kernel
def t22336 : CertTree := (.conflictDup 1 3 5 7)
theorem t22336_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,4,0,0,7,5] [] [] t22336 = true := by
  decide +kernel
def t22335 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t22335_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,4,0,0,7,5] [8] [] t22335 = true := by
  decide +kernel
def t22334 : CertTree := (.branch false t44157 [(2,t44158),(3,t44159),(4,t44160),(7,t44161)])
theorem t22334_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,4,0,7,8,5] [] [] t22334 = true := by
  dsimp only [t22334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44157_ok,t44158_ok,t44159_ok,t44160_ok,t44161_ok]
  decide +kernel
def t22333 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22333_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,4,8,7,0,5] [] [] t22333 = true := by
  decide +kernel
def t22332 : CertTree := (.branch false t44152 [(2,t44153),(3,t44154),(7,t44155),(9,t44156)])
theorem t22332_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,4,0,7,0,5] [] [] t22332 = true := by
  dsimp only [t22332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44152_ok,t44153_ok,t44154_ok,t44155_ok,t44156_ok]
  decide +kernel
def t22331 : CertTree := (.branch false t44147 [(2,t44148),(4,t44149),(7,t44150),(9,t44151)])
theorem t22331_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,4,0,7,0,5] [] [] t22331 = true := by
  dsimp only [t22331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44147_ok,t44148_ok,t44149_ok,t44150_ok,t44151_ok]
  decide +kernel
def t22330 : CertTree := (.conflictDup 1 3 5 7)
theorem t22330_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,4,0,7,0,5] [] [] t22330 = true := by
  decide +kernel
def t22329 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t22329_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,4,0,7,0,5] [8] [] t22329 = true := by
  decide +kernel
def t22328 : CertTree := (.branch false t44142 [(2,t44143),(4,t44144),(7,t44145),(8,t44146)])
theorem t22328_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,4,0,0,8,5] [] [] t22328 = true := by
  dsimp only [t22328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44142_ok,t44143_ok,t44144_ok,t44145_ok,t44146_ok]
  decide +kernel
def t22327 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t22327_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,4,0,8,0,5] [] [] t22327 = true := by
  decide +kernel
def t22326 : CertTree := (.dual 10000 [(290,p 0x175cb4a05a4e292622414834618830c2),(145,p 0x175cb4a05a4e29262241482c518828c2),(869,p 0xbae525025271e314824418820c2)] [])
theorem t22326_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,4,8,0,0,5] [] [] t22326 = true := by
  decide +kernel
def t22325 : CertTree := (.dual 10000 [(286,p 0x175d72d0712830941442083c718838c2),(571,p 0xbaeb968389418420a34518828c2),(1143,p 0x2a4a52)] [])
theorem t22325_ok : checkTreeNode 12 85 9 [1,2,0,7,8,6,4,0,0,0,5] [] [] t22325 = true := by
  decide +kernel
def t22324 : CertTree := (.conflictDup 1 3 5 7)
theorem t22324_ok : checkTreeNode 12 85 9 [1,2,8,7,0,6,4,0,0,0,5] [] [] t22324 = true := by
  decide +kernel
def t22323 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t22323_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,4,0,0,0,5] [8] [] t22323 = true := by
  decide +kernel
def t22322 : CertTree := (.branch false t44137 [(2,t44138),(3,t44139),(5,t44140),(7,t44141)])
theorem t22322_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,4,0,8,7,5] [] [] t22322 = true := by
  dsimp only [t22322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44137_ok,t44138_ok,t44139_ok,t44140_ok,t44141_ok]
  decide +kernel
def t22321 : CertTree := (.conflictDup 6 8 9 11)
theorem t22321_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,4,8,0,7,5] [] [] t22321 = true := by
  decide +kernel
def t22320 : CertTree := (.conflictDup 5 7 9 11)
theorem t22320_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,4,0,0,7,5] [] [] t22320 = true := by
  decide +kernel
def t22319 : CertTree := (.branch false t44132 [(2,t44133),(5,t44134),(7,t44135),(8,t44136)])
theorem t22319_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,4,0,0,7,5] [] [] t22319 = true := by
  dsimp only [t22319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44132_ok,t44133_ok,t44134_ok,t44135_ok,t44136_ok]
  decide +kernel
def t22318 : CertTree := (.branch false t44127 [(3,t44128),(5,t44129),(7,t44130),(8,t44131)])
theorem t22318_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,4,0,0,7,5] [] [] t22318 = true := by
  dsimp only [t22318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44127_ok,t44128_ok,t44129_ok,t44130_ok,t44131_ok]
  decide +kernel
def t22317 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t22317_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,4,0,0,7,5] [8] [] t22317 = true := by
  decide +kernel
def t22316 : CertTree := (.branch false t44122 [(2,t44123),(3,t44124),(5,t44125),(7,t44126)])
theorem t22316_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,4,0,7,8,5] [] [] t22316 = true := by
  dsimp only [t22316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44122_ok,t44123_ok,t44124_ok,t44125_ok,t44126_ok]
  decide +kernel
def t22315 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t22315_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,4,8,7,0,5] [] [] t22315 = true := by
  decide +kernel
def t22314 : CertTree := (.branch false t44117 [(2,t44118),(3,t44119),(7,t44120),(9,t44121)])
theorem t22314_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,4,0,7,0,5] [] [] t22314 = true := by
  dsimp only [t22314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44117_ok,t44118_ok,t44119_ok,t44120_ok,t44121_ok]
  decide +kernel
def t22313 : CertTree := (.branch false t44112 [(2,t44113),(5,t44114),(7,t44115),(9,t44116)])
theorem t22313_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,4,0,7,0,5] [] [] t22313 = true := by
  dsimp only [t22313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44112_ok,t44113_ok,t44114_ok,t44115_ok,t44116_ok]
  decide +kernel
def t22312 : CertTree := (.branch false t44107 [(3,t44108),(5,t44109),(7,t44110),(9,t44111)])
theorem t22312_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,4,0,7,0,5] [] [] t22312 = true := by
  dsimp only [t22312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44107_ok,t44108_ok,t44109_ok,t44110_ok,t44111_ok]
  decide +kernel
def t22311 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t22311_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,4,0,7,0,5] [8] [] t22311 = true := by
  decide +kernel
def t22310 : CertTree := (.conflictDup 3 5 9 11)
theorem t22310_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,4,0,0,8,5] [] [] t22310 = true := by
  decide +kernel
def t22309 : CertTree := (.dual 9999 [(833,p 0x172d492e520e4c831439882c518828c2),(278,p 0x172d492a4a0e44731439882c518828c2),(556,p 0xa528318c)] [])
theorem t22309_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,4,0,8,0,5] [] [] t22309 = true := by
  decide +kernel
def t22308 : CertTree := (.dual 42 [(3,p 0x175cb4a05a4e4c9314398834518828c2),(1,p 0x175cb4a0524e44831431882c518828c2),(1,p 0x1725291a318a1c318818c2)] [])
theorem t22308_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,4,8,0,0,5] [] [] t22308 = true := by
  decide +kernel
def t22307 : CertTree := (.dual 10000 [(286,p 0x175d72d0712830941442083c718838c2),(571,p 0xbaeb968389418420a34518828c2),(1143,p 0x2a4a52)] [])
theorem t22307_ok : checkTreeNode 12 85 9 [1,2,0,7,6,8,4,0,0,0,5] [] [] t22307 = true := by
  decide +kernel
def t22306 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t22306_ok : checkTreeNode 12 85 9 [1,2,8,7,6,0,4,0,0,0,5] [] [] t22306 = true := by
  decide +kernel
def t22305 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t22305_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,4,0,0,0,5] [8] [] t22305 = true := by
  decide +kernel
def t22304 : CertTree := (.dual 9 [(1,p 0xbaa4a0e44731458a41852082902),(1,p 0xaa2420e3c63142108),(1,p 0x4c8420318c)] [])
theorem t22304_ok : checkTreeNode 12 85 9 [1,2,7,0,6,0,4,0,0,8,5] [] [] t22304 = true := by
  decide +kernel
def t22303 : CertTree := (.dual 20 [(1,p 0x172d492e520e4c831478a41852082902),(2,p 0x172d49264a0e3c731458841842082102),(2,p 0x14a508420318c),(1,p 0xa528318c),(2,p 0x5294)] [])
theorem t22303_ok : checkTreeNode 12 85 9 [1,2,7,0,6,0,4,0,8,0,5] [] [] t22303 = true := by
  decide +kernel
def t22302 : CertTree := (.dual 9999 [(435,p 0x175cb4a05a4e4c831478c41852082902),(543,p 0x175cb4a05a4e44831468a41852082902),(326,p 0x2e4a523463142108),(435,p 0x1725291a318a),(326,p 0xb528318c)] [])
theorem t22302_ok : checkTreeNode 12 85 9 [1,2,7,0,6,0,4,8,0,0,5] [] [] t22302 = true := by
  decide +kernel
def t22301 : CertTree := (.dual 20 [(1,p 0x175d72d0716830941488e41872083902),(1,p 0x2eba6420e2106122106),(1,p 0x174c84202108),(2,p 0x2a4a52)] [])
theorem t22301_ok : checkTreeNode 12 85 9 [1,2,7,0,6,8,4,0,0,0,5] [] [] t22301 = true := by
  decide +kernel
def t22300 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t22300_ok : checkTreeNode 12 85 9 [1,2,7,8,6,0,4,0,0,0,5] [] [] t22300 = true := by
  decide +kernel
def t22299 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t22299_ok : checkTreeNode 12 85 9 [1,2,7,0,6,0,4,0,0,0,5] [8] [] t22299 = true := by
  decide +kernel
def t10804 : CertTree := (.branch false t22335 [(2,t22336),(3,t22337),(4,t22338),(7,t22339),(8,t22340)])
theorem t10804_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,4,0,0,7,5] [] [] t10804 = true := by
  dsimp only [t10804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22335_ok,t22336_ok,t22337_ok,t22338_ok,t22339_ok,t22340_ok]
  decide +kernel
def t10803 : CertTree := (.branch false t22329 [(2,t22330),(3,t22331),(4,t22332),(7,t22333),(9,t22334)])
theorem t10803_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,4,0,7,0,5] [] [] t10803 = true := by
  dsimp only [t10803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22329_ok,t22330_ok,t22331_ok,t22332_ok,t22333_ok,t22334_ok]
  decide +kernel
def t10802 : CertTree := (.dual 9998 [(172,p 0x2eb96940b49c5a4c4d13c618830c2),(1035,p 0x2eb94940949c4a4c44d24418820c2),(517,p 0x2e4a523491c318818c2),(690,p 0xa5282108)] [])
theorem t10802_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,4,7,0,0,5] [] [] t10802 = true := by
  decide +kernel
def t10801 : CertTree := (.dual 9999 [(476,p 0x2ebae5a0e2d061482913c718838c2),(476,p 0xbae990838b1c318818c2),(477,p 0xbae890838b1c318818c2)] [])
theorem t10801_ok : checkTreeNode 12 85 8 [1,2,0,0,7,6,4,0,0,0,5] [] [] t10801 = true := by
  decide +kernel
def t10800 : CertTree := (.branch false t22323 [(2,t22324),(4,t22325),(7,t22326),(8,t22327),(9,t22328)])
theorem t10800_ok : checkTreeNode 12 85 8 [1,2,0,7,0,6,4,0,0,0,5] [] [] t10800 = true := by
  dsimp only [t10800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22323_ok,t22324_ok,t22325_ok,t22326_ok,t22327_ok,t22328_ok]
  decide +kernel
def t10799 : CertTree := (.conflictDup 0 3 5 7)
theorem t10799_ok : checkTreeNode 12 85 8 [1,2,7,0,0,6,4,0,0,0,5] [] [] t10799 = true := by
  decide +kernel
def t10798 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t10798_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,4,0,0,0,5] [7] [] t10798 = true := by
  decide +kernel
def t10797 : CertTree := (.branch false t22317 [(2,t22318),(3,t22319),(5,t22320),(7,t22321),(8,t22322)])
theorem t10797_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,4,0,0,7,5] [] [] t10797 = true := by
  dsimp only [t10797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22317_ok,t22318_ok,t22319_ok,t22320_ok,t22321_ok,t22322_ok]
  decide +kernel
def t10796 : CertTree := (.branch false t22311 [(2,t22312),(3,t22313),(5,t22314),(7,t22315),(9,t22316)])
theorem t10796_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,4,0,7,0,5] [] [] t10796 = true := by
  dsimp only [t10796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22311_ok,t22312_ok,t22313_ok,t22314_ok,t22315_ok,t22316_ok]
  decide +kernel
def t10795 : CertTree := (.dual 9999 [(952,p 0x2eb96940b49c990628f2c518828c2),(477,p 0x5c94a478c62891c318818c2)] [])
theorem t10795_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,4,7,0,0,5] [] [] t10795 = true := by
  decide +kernel
def t10794 : CertTree := (.dual 9999 [(476,p 0x2ebae5a0e2d061482913c718838c2),(476,p 0xbae990838b1c318818c2),(477,p 0xbae890838b1c318818c2)] [])
theorem t10794_ok : checkTreeNode 12 85 8 [1,2,0,0,6,7,4,0,0,0,5] [] [] t10794 = true := by
  decide +kernel
def t10793 : CertTree := (.branch false t22305 [(2,t22306),(5,t22307),(7,t22308),(8,t22309),(9,t22310)])
theorem t10793_ok : checkTreeNode 12 85 8 [1,2,0,7,6,0,4,0,0,0,5] [] [] t10793 = true := by
  dsimp only [t10793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22305_ok,t22306_ok,t22307_ok,t22308_ok,t22309_ok,t22310_ok]
  decide +kernel
def t10792 : CertTree := (.branch false t22299 [(3,t22300),(5,t22301),(7,t22302),(8,t22303),(9,t22304)])
theorem t10792_ok : checkTreeNode 12 85 8 [1,2,7,0,6,0,4,0,0,0,5] [] [] t10792 = true := by
  dsimp only [t10792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22299_ok,t22300_ok,t22301_ok,t22302_ok,t22303_ok,t22304_ok]
  decide +kernel
def t10791 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t10791_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,4,0,0,0,5] [7] [] t10791 = true := by
  decide +kernel
def t4416 : CertTree := (.branch false t10798 [(2,t10799),(3,t10800),(4,t10801),(7,t10802),(8,t10803),(9,t10804)])
theorem t4416_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,4,0,0,0,5] [] [] t4416 = true := by
  dsimp only [t4416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10798_ok,t10799_ok,t10800_ok,t10801_ok,t10802_ok,t10803_ok,t10804_ok]
  decide +kernel
def t4415 : CertTree := (.branch false t10791 [(2,t10792),(3,t10793),(5,t10794),(7,t10795),(8,t10796),(9,t10797)])
theorem t4415_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,4,0,0,0,5] [] [] t4415 = true := by
  dsimp only [t4415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10791_ok,t10792_ok,t10793_ok,t10794_ok,t10795_ok,t10796_ok,t10797_ok]
  decide +kernel
end Pure12L85
