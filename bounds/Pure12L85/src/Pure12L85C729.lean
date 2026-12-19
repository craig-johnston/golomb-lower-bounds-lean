import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207749 : CertTree := (.conflictDup 5 7 7 9)
theorem t207749_ok : checkTreeNode 12 85 15 [4,8,1,0,6,10,11,7,14,3,2] [] [] t207749 = true := by
  decide +kernel
def t207748 : CertTree := (.conflictDup 2 5 5 7)
theorem t207748_ok : checkTreeNode 12 85 15 [4,8,1,14,6,10,11,7,0,3,2] [] [] t207748 = true := by
  decide +kernel
def t207747 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207747_ok : checkTreeNode 12 85 15 [4,8,1,0,6,10,11,7,0,3,2] [14] [] t207747 = true := by
  decide +kernel
def t200940 : CertTree := (.branch false t207747 [(3,t207748),(8,t207749)])
theorem t200940_ok : checkTreeNode 12 85 14 [4,8,1,0,6,10,11,7,0,3,2] [] [] t200940 = true := by
  dsimp only [t200940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207747_ok,t207748_ok,t207749_ok]
  decide +kernel
def t185006 : CertTree := (.conflictDup 4 6 8 11)
theorem t185006_ok : checkTreeNode 12 85 13 [4,9,1,0,6,11,8,7,12,3,2] [] [] t185006 = true := by
  decide +kernel
def t185005 : CertTree := (.conflictDup 0 4 5 8)
theorem t185005_ok : checkTreeNode 12 85 13 [4,9,1,12,6,11,8,7,0,3,2] [] [] t185005 = true := by
  decide +kernel
def t185004 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t185004_ok : checkTreeNode 12 85 13 [4,9,1,0,6,11,8,7,0,3,2] [12] [] t185004 = true := by
  decide +kernel
def t185003 : CertTree := (.advance 0 3 t200940)
theorem t185003_ok : checkTreeNode 12 85 13 [4,8,1,0,6,10,11,7,0,3,2] [] [] t185003 = true := by
  dsimp only [t185003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200940_ok]
  decide +kernel
def t185002 : CertTree := (.conflictDup 4 6 8 11)
theorem t185002_ok : checkTreeNode 12 85 13 [4,9,1,0,6,11,7,8,12,3,2] [] [] t185002 = true := by
  decide +kernel
def t185001 : CertTree := (.conflictDup 0 4 5 8)
theorem t185001_ok : checkTreeNode 12 85 13 [4,9,1,12,6,11,7,8,0,3,2] [] [] t185001 = true := by
  decide +kernel
def t185000 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t185000_ok : checkTreeNode 12 85 13 [4,9,1,0,6,11,7,8,0,3,2] [12] [] t185000 = true := by
  decide +kernel
def t184999 : CertTree := (.conflictDup 6 8 8 11)
theorem t184999_ok : checkTreeNode 12 85 13 [4,10,1,0,6,7,9,8,12,3,2] [] [] t184999 = true := by
  decide +kernel
def t184998 : CertTree := (.conflictDup 2 4 4 6)
theorem t184998_ok : checkTreeNode 12 85 13 [4,10,1,12,6,7,9,8,0,3,2] [] [] t184998 = true := by
  decide +kernel
def t184997 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t184997_ok : checkTreeNode 12 85 13 [4,10,1,0,6,7,9,8,0,3,2] [12] [] t184997 = true := by
  decide +kernel
def t184934 : CertTree := (.conflictDup 4 6 8 11)
theorem t184934_ok : checkTreeNode 12 85 13 [7,1,0,9,11,6,4,0,12,3,2] [] [] t184934 = true := by
  decide +kernel
def t184933 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t184933_ok : checkTreeNode 12 85 13 [7,1,0,9,11,6,4,12,0,3,2] [] [] t184933 = true := by
  decide +kernel
def t184932 : CertTree := (.conflictDup 2 4 4 7)
theorem t184932_ok : checkTreeNode 12 85 13 [7,1,12,9,11,6,4,0,0,3,2] [] [] t184932 = true := by
  decide +kernel
def t184931 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t184931_ok : checkTreeNode 12 85 13 [7,1,0,9,11,6,4,0,0,3,2] [12] [] t184931 = true := by
  decide +kernel
def t155871 : CertTree := (.conflictDup 0 3 8 10)
theorem t155871_ok : checkTreeNode 12 85 12 [4,9,1,0,6,0,8,7,11,3,2] [] [] t155871 = true := by
  decide +kernel
def t155870 : CertTree := (.branch false t185004 [(3,t185005),(8,t185006)])
theorem t155870_ok : checkTreeNode 12 85 12 [4,9,1,0,6,11,8,7,0,3,2] [] [] t155870 = true := by
  dsimp only [t155870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185004_ok,t185005_ok,t185006_ok]
  decide +kernel
def t155869 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t155869_ok : checkTreeNode 12 85 12 [4,9,1,11,6,0,8,7,0,3,2] [] [] t155869 = true := by
  decide +kernel
def t155868 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t155868_ok : checkTreeNode 12 85 12 [4,9,1,0,6,0,8,7,0,3,2] [11] [] t155868 = true := by
  decide +kernel
def t155867 : CertTree := (.dual 10001 [(833,p 0x44831468a41842082102),(834,p 0x22398a2c520c2104)] [])
theorem t155867_ok : checkTreeNode 12 85 12 [4,8,1,0,6,0,10,7,11,3,2] [] [] t155867 = true := by
  decide +kernel
def t155866 : CertTree := (.conflictDup 4 6 6 8)
theorem t155866_ok : checkTreeNode 12 85 12 [4,8,1,0,6,11,10,7,0,3,2] [] [] t155866 = true := by
  decide +kernel
def t155865 : CertTree := (.conflictDup 3 5 6 8)
theorem t155865_ok : checkTreeNode 12 85 12 [4,8,1,11,6,0,10,7,0,3,2] [] [] t155865 = true := by
  decide +kernel
def t155864 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t155864_ok : checkTreeNode 12 85 12 [4,8,1,0,6,0,10,7,0,3,2] [11] [] t155864 = true := by
  decide +kernel
def t155863 : CertTree := (.conflictDup 4 6 8 11)
theorem t155863_ok : checkTreeNode 12 85 12 [4,8,1,0,6,10,0,7,11,3,2] [] [] t155863 = true := by
  decide +kernel
def t155862 : CertTree := (.advance 0 2 t185003)
theorem t155862_ok : checkTreeNode 12 85 12 [4,8,1,0,6,10,11,7,0,3,2] [] [] t155862 = true := by
  dsimp only [t155862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185003_ok]
  decide +kernel
def t155861 : CertTree := (.conflictDup 0 2 2 4)
theorem t155861_ok : checkTreeNode 12 85 12 [4,8,1,11,6,10,0,7,0,3,2] [] [] t155861 = true := by
  decide +kernel
def t155860 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t155860_ok : checkTreeNode 12 85 12 [4,8,1,0,6,10,0,7,0,3,2] [11] [] t155860 = true := by
  decide +kernel
def t155859 : CertTree := (.conflictDup 0 3 8 10)
theorem t155859_ok : checkTreeNode 12 85 12 [4,9,1,0,6,0,7,8,11,3,2] [] [] t155859 = true := by
  decide +kernel
def t155858 : CertTree := (.branch false t185000 [(3,t185001),(8,t185002)])
theorem t155858_ok : checkTreeNode 12 85 12 [4,9,1,0,6,11,7,8,0,3,2] [] [] t155858 = true := by
  dsimp only [t155858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185000_ok,t185001_ok,t185002_ok]
  decide +kernel
def t155857 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t155857_ok : checkTreeNode 12 85 12 [4,9,1,11,6,0,7,8,0,3,2] [] [] t155857 = true := by
  decide +kernel
def t155856 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t155856_ok : checkTreeNode 12 85 12 [4,9,1,0,6,0,7,8,0,3,2] [11] [] t155856 = true := by
  decide +kernel
def t155855 : CertTree := (.dual 3 [(1,p 0xf18c5162106)] [])
theorem t155855_ok : checkTreeNode 12 85 12 [4,8,1,0,6,0,7,10,11,3,2] [] [] t155855 = true := by
  decide +kernel
def t155854 : CertTree := (.conflictDup 4 6 6 8)
theorem t155854_ok : checkTreeNode 12 85 12 [4,8,1,0,6,11,7,10,0,3,2] [] [] t155854 = true := by
  decide +kernel
def t155853 : CertTree := (.conflictDup 3 5 6 8)
theorem t155853_ok : checkTreeNode 12 85 12 [4,8,1,11,6,0,7,10,0,3,2] [] [] t155853 = true := by
  decide +kernel
def t155852 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t155852_ok : checkTreeNode 12 85 12 [4,8,1,0,6,0,7,10,0,3,2] [11] [] t155852 = true := by
  decide +kernel
def t155851 : CertTree := (.branch false t184997 [(3,t184998),(8,t184999)])
theorem t155851_ok : checkTreeNode 12 85 12 [4,10,1,0,6,7,9,8,0,3,2] [] [] t155851 = true := by
  dsimp only [t155851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184997_ok,t184998_ok,t184999_ok]
  decide +kernel
def t155743 : CertTree := (.dual 2 [(1,p 0x22420e18a50e18c4)] [])
theorem t155743_ok : checkTreeNode 12 85 12 [7,1,0,9,0,6,4,0,11,3,2] [] [] t155743 = true := by
  decide +kernel
def t155742 : CertTree := (.dual 10001 [(213,p 0x5cb4a05a4e2d262241483c718828c2),(638,p 0x5cb4a05a4e25262239482c518820c2),(1064,p 0x4a5214a50e18c4)] [])
theorem t155742_ok : checkTreeNode 12 85 12 [7,1,0,9,0,6,4,11,0,3,2] [] [] t155742 = true := by
  decide +kernel
def t155741 : CertTree := (.branch false t184931 [(2,t184932),(7,t184933),(8,t184934)])
theorem t155741_ok : checkTreeNode 12 85 12 [7,1,0,9,11,6,4,0,0,3,2] [] [] t155741 = true := by
  dsimp only [t155741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184931_ok,t184932_ok,t184933_ok,t184934_ok]
  decide +kernel
def t155740 : CertTree := (.dual 10000 [(1667,p 0xba2420e21061a2948),(1666,p 0x1744841c314a),(1667,p 0x8420294a)] [])
theorem t155740_ok : checkTreeNode 12 85 12 [7,1,11,9,0,6,4,0,0,3,2] [] [] t155740 = true := by
  decide +kernel
def t155739 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155739_ok : checkTreeNode 12 85 12 [7,1,0,9,0,6,4,0,0,3,2] [11] [] t155739 = true := by
  decide +kernel
def t115948 : CertTree := (.branch false t155868 [(3,t155869),(5,t155870),(8,t155871)])
theorem t115948_ok : checkTreeNode 12 85 11 [4,9,1,0,6,0,8,7,0,3,2] [] [] t115948 = true := by
  dsimp only [t115948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155868_ok,t155869_ok,t155870_ok,t155871_ok]
  decide +kernel
def t115947 : CertTree := (.conflictDup 5 7 7 9)
theorem t115947_ok : checkTreeNode 12 85 11 [4,0,1,0,6,8,9,7,10,3,2] [] [] t115947 = true := by
  decide +kernel
def t115946 : CertTree := (.conflictDup 3 5 6 8)
theorem t115946_ok : checkTreeNode 12 85 11 [4,0,1,10,6,8,9,7,0,3,2] [] [] t115946 = true := by
  decide +kernel
def t115945 : CertTree := (.conflictDup 0 2 4 6)
theorem t115945_ok : checkTreeNode 12 85 11 [4,10,1,0,6,8,9,7,0,3,2] [] [] t115945 = true := by
  decide +kernel
def t115944 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115944_ok : checkTreeNode 12 85 11 [4,0,1,0,6,8,9,7,0,3,2] [10] [] t115944 = true := by
  decide +kernel
def t115943 : CertTree := (.conflictDup 0 3 8 10)
theorem t115943_ok : checkTreeNode 12 85 11 [4,8,1,0,6,0,0,7,10,3,2] [] [] t115943 = true := by
  decide +kernel
def t115942 : CertTree := (.branch false t155864 [(3,t155865),(5,t155866),(8,t155867)])
theorem t115942_ok : checkTreeNode 12 85 11 [4,8,1,0,6,0,10,7,0,3,2] [] [] t115942 = true := by
  dsimp only [t115942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155864_ok,t155865_ok,t155866_ok,t155867_ok]
  decide +kernel
def t115941 : CertTree := (.branch false t155860 [(3,t155861),(6,t155862),(8,t155863)])
theorem t115941_ok : checkTreeNode 12 85 11 [4,8,1,0,6,10,0,7,0,3,2] [] [] t115941 = true := by
  dsimp only [t115941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155860_ok,t155861_ok,t155862_ok,t155863_ok]
  decide +kernel
def t115940 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t115940_ok : checkTreeNode 12 85 11 [4,8,1,10,6,0,0,7,0,3,2] [] [] t115940 = true := by
  decide +kernel
def t115939 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t115939_ok : checkTreeNode 12 85 11 [4,8,1,0,6,0,0,7,0,3,2] [10] [] t115939 = true := by
  decide +kernel
def t115938 : CertTree := (.branch false t155856 [(3,t155857),(5,t155858),(8,t155859)])
theorem t115938_ok : checkTreeNode 12 85 11 [4,9,1,0,6,0,7,8,0,3,2] [] [] t115938 = true := by
  dsimp only [t115938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155856_ok,t155857_ok,t155858_ok,t155859_ok]
  decide +kernel
def t115937 : CertTree := (.conflictDup 5 7 8 11)
theorem t115937_ok : checkTreeNode 12 85 11 [4,0,1,0,6,8,7,9,10,3,2] [] [] t115937 = true := by
  decide +kernel
def t115936 : CertTree := (.conflictDup 3 5 6 8)
theorem t115936_ok : checkTreeNode 12 85 11 [4,0,1,10,6,8,7,9,0,3,2] [] [] t115936 = true := by
  decide +kernel
def t115935 : CertTree := (.conflictDup 0 3 5 7)
theorem t115935_ok : checkTreeNode 12 85 11 [4,10,1,0,6,8,7,9,0,3,2] [] [] t115935 = true := by
  decide +kernel
def t115934 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115934_ok : checkTreeNode 12 85 11 [4,0,1,0,6,8,7,9,0,3,2] [10] [] t115934 = true := by
  decide +kernel
def t115933 : CertTree := (.conflictDup 0 3 8 10)
theorem t115933_ok : checkTreeNode 12 85 11 [4,8,1,0,6,0,7,0,10,3,2] [] [] t115933 = true := by
  decide +kernel
def t115932 : CertTree := (.branch false t155852 [(3,t155853),(5,t155854),(8,t155855)])
theorem t115932_ok : checkTreeNode 12 85 11 [4,8,1,0,6,0,7,10,0,3,2] [] [] t115932 = true := by
  dsimp only [t115932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155852_ok,t155853_ok,t155854_ok,t155855_ok]
  decide +kernel
def t115931 : CertTree := (.dual 9 [(1,p 0xba2420e2c520c2104),(2,p 0x5d12107122106)] [])
theorem t115931_ok : checkTreeNode 12 85 11 [4,8,1,0,6,10,7,0,0,3,2] [] [] t115931 = true := by
  decide +kernel
def t115930 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t115930_ok : checkTreeNode 12 85 11 [4,8,1,10,6,0,7,0,0,3,2] [] [] t115930 = true := by
  decide +kernel
def t115929 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t115929_ok : checkTreeNode 12 85 11 [4,8,1,0,6,0,7,0,0,3,2] [10] [] t115929 = true := by
  decide +kernel
def t115928 : CertTree := (.conflictDup 4 6 8 10)
theorem t115928_ok : checkTreeNode 12 85 11 [4,0,1,0,6,7,9,8,10,3,2] [] [] t115928 = true := by
  decide +kernel
def t115927 : CertTree := (.conflictDup 2 5 6 8)
theorem t115927_ok : checkTreeNode 12 85 11 [4,0,1,10,6,7,9,8,0,3,2] [] [] t115927 = true := by
  decide +kernel
def t115926 : CertTree := (.advance 1 3 t155851)
theorem t115926_ok : checkTreeNode 12 85 11 [4,10,1,0,6,7,9,8,0,3,2] [] [] t115926 = true := by
  dsimp only [t115926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155851_ok]
  decide +kernel
def t115925 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115925_ok : checkTreeNode 12 85 11 [4,0,1,0,6,7,9,8,0,3,2] [10] [] t115925 = true := by
  decide +kernel
def t115924 : CertTree := (.conflictDup 5 7 8 11)
theorem t115924_ok : checkTreeNode 12 85 11 [4,0,1,0,6,7,8,9,10,3,2] [] [] t115924 = true := by
  decide +kernel
def t115923 : CertTree := (.conflictDup 2 5 6 8)
theorem t115923_ok : checkTreeNode 12 85 11 [4,0,1,10,6,7,8,9,0,3,2] [] [] t115923 = true := by
  decide +kernel
def t115922 : CertTree := (.conflictDup 0 3 5 7)
theorem t115922_ok : checkTreeNode 12 85 11 [4,10,1,0,6,7,8,9,0,3,2] [] [] t115922 = true := by
  decide +kernel
def t115921 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t115921_ok : checkTreeNode 12 85 11 [4,0,1,0,6,7,8,9,0,3,2] [10] [] t115921 = true := by
  decide +kernel
def t115644 : CertTree := (.branch false t155739 [(2,t155740),(4,t155741),(7,t155742),(8,t155743)])
theorem t115644_ok : checkTreeNode 12 85 11 [7,1,0,9,0,6,4,0,0,3,2] [] [] t115644 = true := by
  dsimp only [t115644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155739_ok,t155740_ok,t155741_ok,t155742_ok,t155743_ok]
  decide +kernel
def t76790 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76790_ok : checkTreeNode 12 85 10 [4,0,1,0,6,0,8,7,9,3,2] [] [] t76790 = true := by
  decide +kernel
def t76789 : CertTree := (.conflictDup 4 6 6 8)
theorem t76789_ok : checkTreeNode 12 85 10 [4,0,1,0,6,9,8,7,0,3,2] [] [] t76789 = true := by
  decide +kernel
def t76788 : CertTree := (.conflictDup 3 5 6 8)
theorem t76788_ok : checkTreeNode 12 85 10 [4,0,1,9,6,0,8,7,0,3,2] [] [] t76788 = true := by
  decide +kernel
def t76787 : CertTree := (.advance 1 3 t115948)
theorem t76787_ok : checkTreeNode 12 85 10 [4,9,1,0,6,0,8,7,0,3,2] [] [] t76787 = true := by
  dsimp only [t76787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115948_ok]
  decide +kernel
def t76786 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76786_ok : checkTreeNode 12 85 10 [4,0,1,0,6,0,8,7,0,3,2] [9] [] t76786 = true := by
  decide +kernel
def t76785 : CertTree := (.conflictDup 4 6 8 11)
theorem t76785_ok : checkTreeNode 12 85 10 [4,0,1,0,6,8,0,7,9,3,2] [] [] t76785 = true := by
  decide +kernel
def t76784 : CertTree := (.branch false t115944 [(1,t115945),(3,t115946),(8,t115947)])
theorem t76784_ok : checkTreeNode 12 85 10 [4,0,1,0,6,8,9,7,0,3,2] [] [] t76784 = true := by
  dsimp only [t76784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115944_ok,t115945_ok,t115946_ok,t115947_ok]
  decide +kernel
def t76783 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76783_ok : checkTreeNode 12 85 10 [4,0,1,9,6,8,0,7,0,3,2] [] [] t76783 = true := by
  decide +kernel
def t76782 : CertTree := (.conflictDup 0 3 4 6)
theorem t76782_ok : checkTreeNode 12 85 10 [4,9,1,0,6,8,0,7,0,3,2] [] [] t76782 = true := by
  decide +kernel
def t76781 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76781_ok : checkTreeNode 12 85 10 [4,0,1,0,6,8,0,7,0,3,2] [9] [] t76781 = true := by
  decide +kernel
def t76780 : CertTree := (.branch false t115939 [(3,t115940),(5,t115941),(6,t115942),(8,t115943)])
theorem t76780_ok : checkTreeNode 12 85 10 [4,8,1,0,6,0,0,7,0,3,2] [] [] t76780 = true := by
  dsimp only [t76780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115939_ok,t115940_ok,t115941_ok,t115942_ok,t115943_ok]
  decide +kernel
def t76779 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76779_ok : checkTreeNode 12 85 10 [4,0,1,0,6,0,7,8,9,3,2] [] [] t76779 = true := by
  decide +kernel
def t76778 : CertTree := (.conflictDup 4 6 6 8)
theorem t76778_ok : checkTreeNode 12 85 10 [4,0,1,0,6,9,7,8,0,3,2] [] [] t76778 = true := by
  decide +kernel
def t76777 : CertTree := (.conflictDup 3 5 6 8)
theorem t76777_ok : checkTreeNode 12 85 10 [4,0,1,9,6,0,7,8,0,3,2] [] [] t76777 = true := by
  decide +kernel
def t76776 : CertTree := (.advance 1 3 t115938)
theorem t76776_ok : checkTreeNode 12 85 10 [4,9,1,0,6,0,7,8,0,3,2] [] [] t76776 = true := by
  dsimp only [t76776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115938_ok]
  decide +kernel
def t76775 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t76775_ok : checkTreeNode 12 85 10 [4,0,1,0,6,0,7,8,0,3,2] [9] [] t76775 = true := by
  decide +kernel
def t76774 : CertTree := (.conflictDup 4 6 8 11)
theorem t76774_ok : checkTreeNode 12 85 10 [4,0,1,0,6,8,7,0,9,3,2] [] [] t76774 = true := by
  decide +kernel
def t76773 : CertTree := (.branch false t115934 [(1,t115935),(3,t115936),(8,t115937)])
theorem t76773_ok : checkTreeNode 12 85 10 [4,0,1,0,6,8,7,9,0,3,2] [] [] t76773 = true := by
  dsimp only [t76773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115934_ok,t115935_ok,t115936_ok,t115937_ok]
  decide +kernel
def t76772 : CertTree := (.conflictDup 3 5 5 7)
theorem t76772_ok : checkTreeNode 12 85 10 [4,0,1,9,6,8,7,0,0,3,2] [] [] t76772 = true := by
  decide +kernel
def t76771 : CertTree := (.conflictDup 0 3 4 6)
theorem t76771_ok : checkTreeNode 12 85 10 [4,9,1,0,6,8,7,0,0,3,2] [] [] t76771 = true := by
  decide +kernel
def t76770 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76770_ok : checkTreeNode 12 85 10 [4,0,1,0,6,8,7,0,0,3,2] [9] [] t76770 = true := by
  decide +kernel
def t76769 : CertTree := (.branch false t115929 [(3,t115930),(5,t115931),(7,t115932),(8,t115933)])
theorem t76769_ok : checkTreeNode 12 85 10 [4,8,1,0,6,0,7,0,0,3,2] [] [] t76769 = true := by
  dsimp only [t76769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115929_ok,t115930_ok,t115931_ok,t115932_ok,t115933_ok]
  decide +kernel
def t76768 : CertTree := (.dual 8 [(1,p 0x1120e60e728b14830e1882),(1,p 0x88e730b14830e1882)] [])
theorem t76768_ok : checkTreeNode 12 85 10 [4,0,1,0,6,7,0,8,9,3,2] [] [] t76768 = true := by
  decide +kernel
def t76767 : CertTree := (.branch false t115925 [(1,t115926),(3,t115927),(8,t115928)])
theorem t76767_ok : checkTreeNode 12 85 10 [4,0,1,0,6,7,9,8,0,3,2] [] [] t76767 = true := by
  dsimp only [t76767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115925_ok,t115926_ok,t115927_ok,t115928_ok]
  decide +kernel
def t76766 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t76766_ok : checkTreeNode 12 85 10 [4,0,1,9,6,7,0,8,0,3,2] [] [] t76766 = true := by
  decide +kernel
def t76765 : CertTree := (.conflictDup 0 2 4 6)
theorem t76765_ok : checkTreeNode 12 85 10 [4,9,1,0,6,7,0,8,0,3,2] [] [] t76765 = true := by
  decide +kernel
def t76764 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t76764_ok : checkTreeNode 12 85 10 [4,0,1,0,6,7,0,8,0,3,2] [9] [] t76764 = true := by
  decide +kernel
def t76763 : CertTree := (.dual 10000 [(312,p 0x2e5a0e2d0612828f1c83162882),(1251,p 0x990838b14830e1882),(625,p 0x990838910830e1882)] [])
theorem t76763_ok : checkTreeNode 12 85 10 [4,0,1,0,6,7,8,0,9,3,2] [] [] t76763 = true := by
  decide +kernel
def t76762 : CertTree := (.branch false t115921 [(1,t115922),(3,t115923),(8,t115924)])
theorem t76762_ok : checkTreeNode 12 85 10 [4,0,1,0,6,7,8,9,0,3,2] [] [] t76762 = true := by
  dsimp only [t76762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115921_ok,t115922_ok,t115923_ok,t115924_ok]
  decide +kernel
def t76761 : CertTree := (.conflictDup 3 5 5 7)
theorem t76761_ok : checkTreeNode 12 85 10 [4,0,1,9,6,7,8,0,0,3,2] [] [] t76761 = true := by
  decide +kernel
def t76760 : CertTree := (.conflictDup 0 2 4 6)
theorem t76760_ok : checkTreeNode 12 85 10 [4,9,1,0,6,7,8,0,0,3,2] [] [] t76760 = true := by
  decide +kernel
def t76759 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t76759_ok : checkTreeNode 12 85 10 [4,0,1,0,6,7,8,0,0,3,2] [9] [] t76759 = true := by
  decide +kernel
def t76331 : CertTree := (.dual 2 [(1,p 0x21081648e18c4),(1,p 0x2108162108)] [])
theorem t76331_ok : checkTreeNode 12 85 10 [7,1,0,0,0,6,4,0,9,3,2] [] [] t76331 = true := by
  decide +kernel
def t76330 : CertTree := (.dual 10002 [(431,p 0xb96940b49c5a4c45134618828c2),(86,p 0xb96940b49c5a4c44f24418820c2),(949,p 0x2e4a503cb24418818c2)] [])
theorem t76330_ok : checkTreeNode 12 85 10 [7,1,0,0,0,6,4,9,0,3,2] [] [] t76330 = true := by
  decide +kernel
def t76329 : CertTree := (.dual 10000 [(3333,p 0x5d1210710830b1c318818c2),(3334,p 0x2108)] [])
theorem t76329_ok : checkTreeNode 12 85 10 [7,1,0,0,9,6,4,0,0,3,2] [] [] t76329 = true := by
  decide +kernel
def t76328 : CertTree := (.advance 5 7 t115644)
theorem t76328_ok : checkTreeNode 12 85 10 [7,1,0,9,0,6,4,0,0,3,2] [] [] t76328 = true := by
  dsimp only [t76328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115644_ok]
  decide +kernel
def t76327 : CertTree := (.conflictDup 1 3 5 7)
theorem t76327_ok : checkTreeNode 12 85 10 [7,1,9,0,0,6,4,0,0,3,2] [] [] t76327 = true := by
  decide +kernel
def t76326 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t76326_ok : checkTreeNode 12 85 10 [7,1,0,0,0,6,4,0,0,3,2] [9] [] t76326 = true := by
  decide +kernel
def t41526 : CertTree := (.dual 10002 [(311,p 0x2e990628f1883162882),(75,p 0x2a88e628d1483122082),(634,p 0x2688e628d1483122082),(112,p 0x2678e628b1483122082),(74,p 0x2678e628b14830e1882),(249,p 0x1e78e628910830e1882),(75,p 0x1e78c628910830e1882),(174,p 0x3cf18c50e1882),(75,p 0x3cd18c50e1882)] [])
theorem t41526_ok : checkTreeNode 12 85 9 [4,0,1,0,6,0,0,7,8,3,2] [] [] t41526 = true := by
  decide +kernel
def t41525 : CertTree := (.branch false t76786 [(1,t76787),(3,t76788),(5,t76789),(8,t76790)])
theorem t41525_ok : checkTreeNode 12 85 9 [4,0,1,0,6,0,8,7,0,3,2] [] [] t41525 = true := by
  dsimp only [t41525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76786_ok,t76787_ok,t76788_ok,t76789_ok,t76790_ok]
  decide +kernel
def t41524 : CertTree := (.branch false t76781 [(1,t76782),(3,t76783),(6,t76784),(8,t76785)])
theorem t41524_ok : checkTreeNode 12 85 9 [4,0,1,0,6,8,0,7,0,3,2] [] [] t41524 = true := by
  dsimp only [t41524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76781_ok,t76782_ok,t76783_ok,t76784_ok,t76785_ok]
  decide +kernel
def t41523 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t41523_ok : checkTreeNode 12 85 9 [4,0,1,8,6,0,0,7,0,3,2] [] [] t41523 = true := by
  decide +kernel
def t41522 : CertTree := (.advance 1 3 t76780)
theorem t41522_ok : checkTreeNode 12 85 9 [4,8,1,0,6,0,0,7,0,3,2] [] [] t41522 = true := by
  dsimp only [t41522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76780_ok]
  decide +kernel
def t41521 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t41521_ok : checkTreeNode 12 85 9 [4,0,1,0,6,0,0,7,0,3,2] [8] [] t41521 = true := by
  decide +kernel
def t41520 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t41520_ok : checkTreeNode 12 85 9 [4,0,1,0,6,0,7,0,8,3,2] [] [] t41520 = true := by
  decide +kernel
def t41519 : CertTree := (.branch false t76775 [(1,t76776),(3,t76777),(5,t76778),(8,t76779)])
theorem t41519_ok : checkTreeNode 12 85 9 [4,0,1,0,6,0,7,8,0,3,2] [] [] t41519 = true := by
  dsimp only [t41519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76775_ok,t76776_ok,t76777_ok,t76778_ok,t76779_ok]
  decide +kernel
def t41518 : CertTree := (.branch false t76770 [(1,t76771),(3,t76772),(7,t76773),(8,t76774)])
theorem t41518_ok : checkTreeNode 12 85 9 [4,0,1,0,6,8,7,0,0,3,2] [] [] t41518 = true := by
  dsimp only [t41518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76770_ok,t76771_ok,t76772_ok,t76773_ok,t76774_ok]
  decide +kernel
def t41517 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t41517_ok : checkTreeNode 12 85 9 [4,0,1,8,6,0,7,0,0,3,2] [] [] t41517 = true := by
  decide +kernel
def t41516 : CertTree := (.advance 1 3 t76769)
theorem t41516_ok : checkTreeNode 12 85 9 [4,8,1,0,6,0,7,0,0,3,2] [] [] t41516 = true := by
  dsimp only [t41516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76769_ok]
  decide +kernel
def t41515 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t41515_ok : checkTreeNode 12 85 9 [4,0,1,0,6,0,7,0,0,3,2] [8] [] t41515 = true := by
  decide +kernel
def t41514 : CertTree := (.conflictDup 4 6 8 11)
theorem t41514_ok : checkTreeNode 12 85 9 [4,0,1,0,6,7,0,0,8,3,2] [] [] t41514 = true := by
  decide +kernel
def t41513 : CertTree := (.branch false t76764 [(1,t76765),(3,t76766),(6,t76767),(8,t76768)])
theorem t41513_ok : checkTreeNode 12 85 9 [4,0,1,0,6,7,0,8,0,3,2] [] [] t41513 = true := by
  dsimp only [t41513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76764_ok,t76765_ok,t76766_ok,t76767_ok,t76768_ok]
  decide +kernel
def t41512 : CertTree := (.branch false t76759 [(1,t76760),(3,t76761),(7,t76762),(8,t76763)])
theorem t41512_ok : checkTreeNode 12 85 9 [4,0,1,0,6,7,8,0,0,3,2] [] [] t41512 = true := by
  dsimp only [t41512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76759_ok,t76760_ok,t76761_ok,t76762_ok,t76763_ok]
  decide +kernel
def t41511 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t41511_ok : checkTreeNode 12 85 9 [4,0,1,8,6,7,0,0,0,3,2] [] [] t41511 = true := by
  decide +kernel
def t41510 : CertTree := (.conflictDup 0 3 4 6)
theorem t41510_ok : checkTreeNode 12 85 9 [4,8,1,0,6,7,0,0,0,3,2] [] [] t41510 = true := by
  decide +kernel
def t41509 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t41509_ok : checkTreeNode 12 85 9 [4,0,1,0,6,7,0,0,0,3,2] [8] [] t41509 = true := by
  decide +kernel
def t41156 : CertTree := (.branch false t76326 [(2,t76327),(3,t76328),(4,t76329),(7,t76330),(8,t76331)])
theorem t41156_ok : checkTreeNode 12 85 9 [7,1,0,0,0,6,4,0,0,3,2] [] [] t41156 = true := by
  dsimp only [t41156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76326_ok,t76327_ok,t76328_ok,t76329_ok,t76330_ok,t76331_ok]
  decide +kernel
def t20519 : CertTree := (.dual 16 [(3,p 0xba278e628b14830e1882),(1,p 0x89e78e628b14830e1882)] [])
theorem t20519_ok : checkTreeNode 12 85 8 [4,0,1,0,6,0,0,0,7,3,2] [] [] t20519 = true := by
  decide +kernel
def t20518 : CertTree := (.branch false t41521 [(1,t41522),(3,t41523),(5,t41524),(6,t41525),(8,t41526)])
theorem t20518_ok : checkTreeNode 12 85 8 [4,0,1,0,6,0,0,7,0,3,2] [] [] t20518 = true := by
  dsimp only [t20518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41521_ok,t41522_ok,t41523_ok,t41524_ok,t41525_ok,t41526_ok]
  decide +kernel
def t20517 : CertTree := (.branch false t41515 [(1,t41516),(3,t41517),(5,t41518),(7,t41519),(8,t41520)])
theorem t20517_ok : checkTreeNode 12 85 8 [4,0,1,0,6,0,7,0,0,3,2] [] [] t20517 = true := by
  dsimp only [t20517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41515_ok,t41516_ok,t41517_ok,t41518_ok,t41519_ok,t41520_ok]
  decide +kernel
def t20516 : CertTree := (.branch false t41509 [(1,t41510),(3,t41511),(6,t41512),(7,t41513),(8,t41514)])
theorem t20516_ok : checkTreeNode 12 85 8 [4,0,1,0,6,7,0,0,0,3,2] [] [] t20516 = true := by
  dsimp only [t20516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41509_ok,t41510_ok,t41511_ok,t41512_ok,t41513_ok,t41514_ok]
  decide +kernel
def t20515 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t20515_ok : checkTreeNode 12 85 8 [4,0,1,7,6,0,0,0,0,3,2] [] [] t20515 = true := by
  decide +kernel
def t20514 : CertTree := (.dual 8 [(1,p 0x175513c731458a41852082102),(1,p 0x4d13c63182108),(2,p 0x2689e318c),(1,p 0x89e318c)] [])
theorem t20514_ok : checkTreeNode 12 85 8 [4,7,1,0,6,0,0,0,0,3,2] [] [] t20514 = true := by
  decide +kernel
def t20513 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t20513_ok : checkTreeNode 12 85 8 [4,0,1,0,6,0,0,0,0,3,2] [7] [] t20513 = true := by
  decide +kernel
def t20240 : CertTree := (.conflictDup 5 7 8 10)
theorem t20240_ok : checkTreeNode 12 85 8 [0,1,0,0,0,6,4,0,7,3,2] [] [] t20240 = true := by
  decide +kernel
def t20239 : CertTree := (.dual 10003 [(455,p 0xb96940a49c89a58a3109),(454,p 0xb96940949c89a58a3109),(455,p 0xb96940949c89a4883109),(454,p 0x5),(3637,p 0x3)] [])
theorem t20239_ok : checkTreeNode 12 85 8 [0,1,0,0,0,6,4,7,0,3,2] [] [] t20239 = true := by
  decide +kernel
def t20238 : CertTree := (.dual 10000 [(106,p 0x175cb41c5a0c2d052288e310f),(639,p 0x175cb41c420c21051e58a310b),(851,p 0x5d12107163863107),(106,p 0x129485),(3298,p 0x3)] [])
theorem t20238_ok : checkTreeNode 12 85 8 [0,1,0,0,7,6,4,0,0,3,2] [] [] t20238 = true := by
  decide +kernel
def t20237 : CertTree := (.dual 10003 [(667,p 0x175cb41c5a0c44729068c3109),(666,p 0xba2420e3c52904883107)] [])
theorem t20237_ok : checkTreeNode 12 85 8 [0,1,0,7,0,6,4,0,0,3,2] [] [] t20237 = true := by
  decide +kernel
def t20236 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f18830a410b),(1,p 0x175c941c420c3cd1483084109),(2,p 0x175c841c420c3cd1083084109),(3,p 0x1744841c68a4207),(1,p 0x84205884205),(15,p 0x3)] [])
theorem t20236_ok : checkTreeNode 12 85 8 [0,1,7,0,0,6,4,0,0,3,2] [] [] t20236 = true := by
  decide +kernel
def t20235 : CertTree := (.advance 0 2 t41156)
theorem t20235_ok : checkTreeNode 12 85 8 [7,1,0,0,0,6,4,0,0,3,2] [] [] t20235 = true := by
  dsimp only [t20235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41156_ok]
  decide +kernel
def t20234 : CertTree := (.dual 48 [(2,p 0x2eb96838941889e68a310b),(1,p 0x2eb92838841879a5883109),(2,p 0x2eb90838841879a4883109),(3,p 0x1744841c6963863107),(1,p 0x84205884205),(15,p 0x3)] [])
theorem t20234_ok : checkTreeNode 12 85 8 [0,1,0,0,0,6,4,0,0,3,2] [7] [] t20234 = true := by
  decide +kernel
def t9522 : CertTree := (.branch false t20513 [(1,t20514),(3,t20515),(5,t20516),(6,t20517),(7,t20518),(8,t20519)])
theorem t9522_ok : checkTreeNode 12 85 7 [4,0,1,0,6,0,0,0,0,3,2] [] [] t9522 = true := by
  dsimp only [t9522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20513_ok,t20514_ok,t20515_ok,t20516_ok,t20517_ok,t20518_ok,t20519_ok]
  decide +kernel
def t9521 : CertTree := (.dual 10001 [(60,p 0x2eba689e39481ca3162882),(181,p 0x2eba689e39481ca3122082),(964,p 0x2eba689e314814a3122082),(60,p 0x2eaa689e314814a3122082),(181,p 0x2e9a289e314814a3122082),(120,p 0x174513cd14a4122082),(121,p 0x4d144f14a50e1882)] [])
theorem t9521_ok : checkTreeNode 12 85 7 [4,0,1,6,0,0,0,0,0,3,2] [] [] t9521 = true := by
  decide +kernel
def t9520 : CertTree := (.dual 5 [(1,p 0xba279a5922106),(1,p 0x2a89e6962108),(2,p 0x89e6962108),(1,p 0x2279a294a)] [])
theorem t9520_ok : checkTreeNode 12 85 7 [4,6,1,0,0,0,0,0,0,3,2] [] [] t9520 = true := by
  decide +kernel
def t9519 : CertTree := (.dual 48 [(2,p 0x5d75d344f1883162882),(1,p 0x5d74d13cd1483122082),(2,p 0x5d74513cd1083122082),(3,p 0x174513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t9519_ok : checkTreeNode 12 85 7 [4,0,1,0,0,0,0,0,0,3,2] [6] [] t9519 = true := by
  decide +kernel
def t9202 : CertTree := (.dual 9999 [(714,p 0x172d072679e58a3109),(1429,p 0x1121071e6963863107)] [])
theorem t9202_ok : checkTreeNode 12 85 7 [0,1,0,0,0,0,4,0,6,3,2] [] [] t9202 = true := by
  decide +kernel
def t9201 : CertTree := (.dual 10003 [(323,p 0x2e5a502d272a89e68a310b),(322,p 0x2e5a502d272689e68a310b),(323,p 0x2e5a502d272689a58a3109),(322,p 0x1e5923863107)] [])
theorem t9201_ok : checkTreeNode 12 85 7 [0,1,0,0,0,0,4,6,0,3,2] [] [] t9201 = true := by
  decide +kernel
def t9200 : CertTree := (.branch false t20234 [(0,t20235),(2,t20236),(3,t20237),(4,t20238),(7,t20239),(8,t20240)])
theorem t9200_ok : checkTreeNode 12 85 7 [0,1,0,0,0,6,4,0,0,3,2] [] [] t9200 = true := by
  dsimp only [t9200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20234_ok,t20235_ok,t20236_ok,t20237_ok,t20238_ok,t20239_ok,t20240_ok]
  decide +kernel
end Pure12L85
