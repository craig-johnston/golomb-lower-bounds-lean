import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210814 : CertTree := (.conflictDup 0 3 8 11)
theorem t210814_ok : checkTreeNode 12 85 17 [2,1,16,8,7,6,11,12,10,4,5] [] [] t210814 = true := by
  decide +kernel
def t210813 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210813_ok : checkTreeNode 12 85 17 [2,1,0,8,7,6,11,12,10,4,5] [16] [] t210813 = true := by
  decide +kernel
def t209942 : CertTree := (.branch false t210813 [(2,t210814)])
theorem t209942_ok : checkTreeNode 12 85 16 [2,1,0,8,7,6,11,12,10,4,5] [] [] t209942 = true := by
  dsimp only [t209942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210813_ok,t210814_ok]
  decide +kernel
def t209941 : CertTree := (.conflictDup 1 3 8 11)
theorem t209941_ok : checkTreeNode 12 85 16 [2,1,15,8,6,12,10,13,7,4,5] [] [] t209941 = true := by
  decide +kernel
def t209940 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209940_ok : checkTreeNode 12 85 16 [2,1,0,8,6,12,10,13,7,4,5] [15] [] t209940 = true := by
  decide +kernel
def t207062 : CertTree := (.advance 3 5 t209942)
theorem t207062_ok : checkTreeNode 12 85 15 [2,1,0,8,7,6,11,12,10,4,5] [] [] t207062 = true := by
  dsimp only [t207062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209942_ok]
  decide +kernel
def t207061 : CertTree := (.branch false t209940 [(2,t209941)])
theorem t207061_ok : checkTreeNode 12 85 15 [2,1,0,8,6,12,10,13,7,4,5] [] [] t207061 = true := by
  dsimp only [t207061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209940_ok,t209941_ok]
  decide +kernel
def t198692 : CertTree := (.advance 8 10 t207062)
theorem t198692_ok : checkTreeNode 12 85 14 [2,1,0,8,7,6,11,12,10,4,5] [] [] t198692 = true := by
  dsimp only [t198692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207062_ok]
  decide +kernel
def t198691 : CertTree := (.conflictDup 4 6 7 9)
theorem t198691_ok : checkTreeNode 12 85 14 [2,1,0,7,13,6,10,11,8,4,5] [] [] t198691 = true := by
  decide +kernel
def t198690 : CertTree := (.conflictDup 0 4 7 10)
theorem t198690_ok : checkTreeNode 12 85 14 [2,1,13,7,0,6,10,11,8,4,5] [] [] t198690 = true := by
  decide +kernel
def t198689 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198689_ok : checkTreeNode 12 85 14 [2,1,0,7,0,6,10,11,8,4,5] [13] [] t198689 = true := by
  decide +kernel
def t198688 : CertTree := (.conflictDup 5 7 7 10)
theorem t198688_ok : checkTreeNode 12 85 14 [2,1,0,8,6,13,10,12,7,4,5] [] [] t198688 = true := by
  decide +kernel
def t198687 : CertTree := (.conflictDup 0 3 8 11)
theorem t198687_ok : checkTreeNode 12 85 14 [2,1,13,8,6,0,10,12,7,4,5] [] [] t198687 = true := by
  decide +kernel
def t198686 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198686_ok : checkTreeNode 12 85 14 [2,1,0,8,6,0,10,12,7,4,5] [13] [] t198686 = true := by
  decide +kernel
def t198685 : CertTree := (.advance 3 5 t207061)
theorem t198685_ok : checkTreeNode 12 85 14 [2,1,0,8,6,12,10,13,7,4,5] [] [] t198685 = true := by
  dsimp only [t198685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207061_ok]
  decide +kernel
def t198684 : CertTree := (.conflictDup 0 3 8 11)
theorem t198684_ok : checkTreeNode 12 85 14 [2,1,13,8,6,12,10,0,7,4,5] [] [] t198684 = true := by
  decide +kernel
def t198683 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198683_ok : checkTreeNode 12 85 14 [2,1,0,8,6,12,10,0,7,4,5] [13] [] t198683 = true := by
  decide +kernel
def t198682 : CertTree := (.conflictDup 4 7 7 10)
theorem t198682_ok : checkTreeNode 12 85 14 [2,1,11,0,6,10,8,7,13,4,5] [] [] t198682 = true := by
  decide +kernel
def t198681 : CertTree := (.conflictDup 1 4 5 8)
theorem t198681_ok : checkTreeNode 12 85 14 [2,1,11,13,6,10,8,7,0,4,5] [] [] t198681 = true := by
  decide +kernel
def t198680 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198680_ok : checkTreeNode 12 85 14 [2,1,11,0,6,10,8,7,0,4,5] [13] [] t198680 = true := by
  decide +kernel
def t179934 : CertTree := (.conflictDup 6 8 8 11)
theorem t179934_ok : checkTreeNode 12 85 13 [2,1,0,10,7,6,8,12,11,4,5] [] [] t179934 = true := by
  decide +kernel
def t179933 : CertTree := (.conflictDup 0 3 8 10)
theorem t179933_ok : checkTreeNode 12 85 13 [2,1,12,10,7,6,8,0,11,4,5] [] [] t179933 = true := by
  decide +kernel
def t179932 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179932_ok : checkTreeNode 12 85 13 [2,1,0,10,7,6,8,0,11,4,5] [12] [] t179932 = true := by
  decide +kernel
def t179931 : CertTree := (.conflictDup 4 7 8 11)
theorem t179931_ok : checkTreeNode 12 85 13 [2,1,0,10,7,6,8,11,12,4,5] [] [] t179931 = true := by
  decide +kernel
def t179930 : CertTree := (.conflictDup 0 4 5 8)
theorem t179930_ok : checkTreeNode 12 85 13 [2,1,12,10,7,6,8,11,0,4,5] [] [] t179930 = true := by
  decide +kernel
def t179929 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179929_ok : checkTreeNode 12 85 13 [2,1,0,10,7,6,8,11,0,4,5] [12] [] t179929 = true := by
  decide +kernel
def t179928 : CertTree := (.advance 4 6 t198692)
theorem t179928_ok : checkTreeNode 12 85 13 [2,1,0,8,7,6,11,12,10,4,5] [] [] t179928 = true := by
  dsimp only [t179928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198692_ok]
  decide +kernel
def t179927 : CertTree := (.conflictDup 1 3 4 6)
theorem t179927_ok : checkTreeNode 12 85 13 [2,1,12,8,7,6,11,0,10,4,5] [] [] t179927 = true := by
  decide +kernel
def t179926 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179926_ok : checkTreeNode 12 85 13 [2,1,0,8,7,6,11,0,10,4,5] [12] [] t179926 = true := by
  decide +kernel
def t179925 : CertTree := (.branch false t198689 [(2,t198690),(4,t198691)])
theorem t179925_ok : checkTreeNode 12 85 13 [2,1,0,7,0,6,10,11,8,4,5] [] [] t179925 = true := by
  dsimp only [t179925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198689_ok,t198690_ok,t198691_ok]
  decide +kernel
def t179924 : CertTree := (.conflictDup 4 7 7 11)
theorem t179924_ok : checkTreeNode 12 85 13 [2,1,0,7,12,6,10,8,11,4,5] [] [] t179924 = true := by
  decide +kernel
def t179923 : CertTree := (.conflictDup 1 4 8 11)
theorem t179923_ok : checkTreeNode 12 85 13 [2,1,12,7,0,6,10,8,11,4,5] [] [] t179923 = true := by
  decide +kernel
def t179922 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179922_ok : checkTreeNode 12 85 13 [2,1,0,7,0,6,10,8,11,4,5] [12] [] t179922 = true := by
  decide +kernel
def t179921 : CertTree := (.conflictDup 3 6 7 10)
theorem t179921_ok : checkTreeNode 12 85 13 [2,1,0,7,12,6,8,10,11,4,5] [] [] t179921 = true := by
  decide +kernel
def t179920 : CertTree := (.conflictDup 1 4 8 11)
theorem t179920_ok : checkTreeNode 12 85 13 [2,1,12,7,0,6,8,10,11,4,5] [] [] t179920 = true := by
  decide +kernel
def t179919 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179919_ok : checkTreeNode 12 85 13 [2,1,0,7,0,6,8,10,11,4,5] [12] [] t179919 = true := by
  decide +kernel
def t179918 : CertTree := (.conflictDup 6 8 8 11)
theorem t179918_ok : checkTreeNode 12 85 13 [2,1,0,7,10,6,8,12,11,4,5] [] [] t179918 = true := by
  decide +kernel
def t179917 : CertTree := (.conflictDup 1 4 8 11)
theorem t179917_ok : checkTreeNode 12 85 13 [2,1,12,7,10,6,8,0,11,4,5] [] [] t179917 = true := by
  decide +kernel
def t179916 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179916_ok : checkTreeNode 12 85 13 [2,1,0,7,10,6,8,0,11,4,5] [12] [] t179916 = true := by
  decide +kernel
def t179915 : CertTree := (.conflictDup 4 6 8 10)
theorem t179915_ok : checkTreeNode 12 85 13 [2,1,0,7,10,6,8,11,12,4,5] [] [] t179915 = true := by
  decide +kernel
def t179914 : CertTree := (.conflictDup 2 4 6 8)
theorem t179914_ok : checkTreeNode 12 85 13 [2,1,12,7,10,6,8,11,0,4,5] [] [] t179914 = true := by
  decide +kernel
def t179913 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179913_ok : checkTreeNode 12 85 13 [2,1,0,7,10,6,8,11,0,4,5] [12] [] t179913 = true := by
  decide +kernel
def t179912 : CertTree := (.branch false t198686 [(2,t198687),(5,t198688)])
theorem t179912_ok : checkTreeNode 12 85 13 [2,1,0,8,6,0,10,12,7,4,5] [] [] t179912 = true := by
  dsimp only [t179912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198686_ok,t198687_ok,t198688_ok]
  decide +kernel
def t179911 : CertTree := (.branch false t198683 [(2,t198684),(7,t198685)])
theorem t179911_ok : checkTreeNode 12 85 13 [2,1,0,8,6,12,10,0,7,4,5] [] [] t179911 = true := by
  dsimp only [t179911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198683_ok,t198684_ok,t198685_ok]
  decide +kernel
def t179910 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t179910_ok : checkTreeNode 12 85 13 [2,1,12,8,6,0,10,0,7,4,5] [] [] t179910 = true := by
  decide +kernel
def t179909 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t179909_ok : checkTreeNode 12 85 13 [2,1,0,8,6,0,10,0,7,4,5] [12] [] t179909 = true := by
  decide +kernel
def t179908 : CertTree := (.conflictDup 4 6 8 10)
theorem t179908_ok : checkTreeNode 12 85 13 [2,1,0,11,6,10,8,7,12,4,5] [] [] t179908 = true := by
  decide +kernel
def t179907 : CertTree := (.conflictDup 0 3 6 8)
theorem t179907_ok : checkTreeNode 12 85 13 [2,1,12,11,6,10,8,7,0,4,5] [] [] t179907 = true := by
  decide +kernel
def t179906 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179906_ok : checkTreeNode 12 85 13 [2,1,0,11,6,10,8,7,0,4,5] [12] [] t179906 = true := by
  decide +kernel
def t179905 : CertTree := (.branch false t198680 [(3,t198681),(8,t198682)])
theorem t179905_ok : checkTreeNode 12 85 13 [2,1,11,0,6,10,8,7,0,4,5] [] [] t179905 = true := by
  dsimp only [t179905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198680_ok,t198681_ok,t198682_ok]
  decide +kernel
def t179904 : CertTree := (.conflictDup 3 5 8 10)
theorem t179904_ok : checkTreeNode 12 85 13 [2,1,0,10,6,11,8,7,12,4,5] [] [] t179904 = true := by
  decide +kernel
def t179903 : CertTree := (.conflictDup 0 3 6 8)
theorem t179903_ok : checkTreeNode 12 85 13 [2,1,12,10,6,11,8,7,0,4,5] [] [] t179903 = true := by
  decide +kernel
def t179902 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179902_ok : checkTreeNode 12 85 13 [2,1,0,10,6,11,8,7,0,4,5] [12] [] t179902 = true := by
  decide +kernel
def t179901 : CertTree := (.conflictDup 5 7 8 11)
theorem t179901_ok : checkTreeNode 12 85 13 [2,1,0,10,6,8,12,7,11,4,5] [] [] t179901 = true := by
  decide +kernel
def t179900 : CertTree := (.conflictDup 0 3 8 10)
theorem t179900_ok : checkTreeNode 12 85 13 [2,1,12,10,6,8,0,7,11,4,5] [] [] t179900 = true := by
  decide +kernel
def t179899 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t179899_ok : checkTreeNode 12 85 13 [2,1,0,10,6,8,0,7,11,4,5] [12] [] t179899 = true := by
  decide +kernel
def t179898 : CertTree := (.conflictDup 3 5 8 10)
theorem t179898_ok : checkTreeNode 12 85 13 [2,1,0,10,6,8,11,7,12,4,5] [] [] t179898 = true := by
  decide +kernel
def t179897 : CertTree := (.conflictDup 0 4 4 7)
theorem t179897_ok : checkTreeNode 12 85 13 [2,1,12,10,6,8,11,7,0,4,5] [] [] t179897 = true := by
  decide +kernel
def t179896 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179896_ok : checkTreeNode 12 85 13 [2,1,0,10,6,8,11,7,0,4,5] [12] [] t179896 = true := by
  decide +kernel
def t179895 : CertTree := (.conflictDup 5 7 7 10)
theorem t179895_ok : checkTreeNode 12 85 13 [2,1,0,8,6,12,10,7,11,4,5] [] [] t179895 = true := by
  decide +kernel
def t179894 : CertTree := (.conflictDup 2 4 8 11)
theorem t179894_ok : checkTreeNode 12 85 13 [2,1,12,8,6,0,10,7,11,4,5] [] [] t179894 = true := by
  decide +kernel
def t179893 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179893_ok : checkTreeNode 12 85 13 [2,1,0,8,6,0,10,7,11,4,5] [12] [] t179893 = true := by
  decide +kernel
def t179892 : CertTree := (.conflictDup 5 7 7 10)
theorem t179892_ok : checkTreeNode 12 85 13 [2,1,0,8,6,10,12,7,11,4,5] [] [] t179892 = true := by
  decide +kernel
def t179891 : CertTree := (.conflictDup 2 4 8 11)
theorem t179891_ok : checkTreeNode 12 85 13 [2,1,12,8,6,10,0,7,11,4,5] [] [] t179891 = true := by
  decide +kernel
def t179890 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t179890_ok : checkTreeNode 12 85 13 [2,1,0,8,6,10,0,7,11,4,5] [12] [] t179890 = true := by
  decide +kernel
def t179889 : CertTree := (.conflictDup 5 7 8 11)
theorem t179889_ok : checkTreeNode 12 85 13 [2,1,0,8,6,10,11,7,12,4,5] [] [] t179889 = true := by
  decide +kernel
def t179888 : CertTree := (.conflictDup 1 4 5 7)
theorem t179888_ok : checkTreeNode 12 85 13 [2,1,12,8,6,10,11,7,0,4,5] [] [] t179888 = true := by
  decide +kernel
def t179887 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179887_ok : checkTreeNode 12 85 13 [2,1,0,8,6,10,11,7,0,4,5] [12] [] t179887 = true := by
  decide +kernel
def t148024 : CertTree := (.conflictDup 6 8 8 11)
theorem t148024_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,11,8,10,4,5] [] [] t148024 = true := by
  decide +kernel
def t148023 : CertTree := (.conflictDup 3 5 7 9)
theorem t148023_ok : checkTreeNode 12 85 12 [2,1,0,11,7,6,0,8,10,4,5] [] [] t148023 = true := by
  decide +kernel
def t148022 : CertTree := (.conflictDup 0 3 8 10)
theorem t148022_ok : checkTreeNode 12 85 12 [2,1,11,0,7,6,0,8,10,4,5] [] [] t148022 = true := by
  decide +kernel
def t148021 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148021_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,0,8,10,4,5] [11] [] t148021 = true := by
  decide +kernel
def t148020 : CertTree := (.conflictDup 4 7 7 10)
theorem t148020_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,10,8,11,4,5] [] [] t148020 = true := by
  decide +kernel
def t148019 : CertTree := (.conflictDup 3 5 6 8)
theorem t148019_ok : checkTreeNode 12 85 12 [2,1,0,11,7,6,10,8,0,4,5] [] [] t148019 = true := by
  decide +kernel
def t148018 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t148018_ok : checkTreeNode 12 85 12 [2,1,11,0,7,6,10,8,0,4,5] [] [] t148018 = true := by
  decide +kernel
def t148017 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148017_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,10,8,0,4,5] [11] [] t148017 = true := by
  decide +kernel
def t148016 : CertTree := (.conflictDup 3 6 7 10)
theorem t148016_ok : checkTreeNode 12 85 12 [2,1,0,10,7,6,0,8,11,4,5] [] [] t148016 = true := by
  decide +kernel
def t148015 : CertTree := (.conflictDup 3 5 5 7)
theorem t148015_ok : checkTreeNode 12 85 12 [2,1,0,10,7,6,11,8,0,4,5] [] [] t148015 = true := by
  decide +kernel
def t148014 : CertTree := (.dual 10000 [(741,p 0x5cb4a0890730839439c8),(740,p 0x2e5a5044839839ca),(371,p 0x5a523c739839ca)] [])
theorem t148014_ok : checkTreeNode 12 85 12 [2,1,11,10,7,6,0,8,0,4,5] [] [] t148014 = true := by
  decide +kernel
def t148013 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148013_ok : checkTreeNode 12 85 12 [2,1,0,10,7,6,0,8,0,4,5] [11] [] t148013 = true := by
  decide +kernel
def t148012 : CertTree := (.conflictDup 4 7 7 9)
theorem t148012_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,8,10,11,4,5] [] [] t148012 = true := by
  decide +kernel
def t148011 : CertTree := (.conflictDup 3 5 6 8)
theorem t148011_ok : checkTreeNode 12 85 12 [2,1,0,11,7,6,8,10,0,4,5] [] [] t148011 = true := by
  decide +kernel
def t148010 : CertTree := (.conflictDup 0 3 5 7)
theorem t148010_ok : checkTreeNode 12 85 12 [2,1,11,0,7,6,8,10,0,4,5] [] [] t148010 = true := by
  decide +kernel
def t148009 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148009_ok : checkTreeNode 12 85 12 [2,1,0,0,7,6,8,10,0,4,5] [11] [] t148009 = true := by
  decide +kernel
def t148008 : CertTree := (.branch false t179932 [(2,t179933),(7,t179934)])
theorem t148008_ok : checkTreeNode 12 85 12 [2,1,0,10,7,6,8,0,11,4,5] [] [] t148008 = true := by
  dsimp only [t148008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179932_ok,t179933_ok,t179934_ok]
  decide +kernel
def t148007 : CertTree := (.branch false t179929 [(2,t179930),(8,t179931)])
theorem t148007_ok : checkTreeNode 12 85 12 [2,1,0,10,7,6,8,11,0,4,5] [] [] t148007 = true := by
  dsimp only [t148007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179929_ok,t179930_ok,t179931_ok]
  decide +kernel
def t148006 : CertTree := (.conflictDup 0 3 5 7)
theorem t148006_ok : checkTreeNode 12 85 12 [2,1,11,10,7,6,8,0,0,4,5] [] [] t148006 = true := by
  decide +kernel
def t148005 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148005_ok : checkTreeNode 12 85 12 [2,1,0,10,7,6,8,0,0,4,5] [11] [] t148005 = true := by
  decide +kernel
def t148004 : CertTree := (.conflictDup 3 6 7 9)
theorem t148004_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,0,11,10,4,5] [] [] t148004 = true := by
  decide +kernel
def t148003 : CertTree := (.branch false t179926 [(2,t179927),(7,t179928)])
theorem t148003_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,11,0,10,4,5] [] [] t148003 = true := by
  dsimp only [t148003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179926_ok,t179927_ok,t179928_ok]
  decide +kernel
def t148002 : CertTree := (.conflictDup 2 4 8 11)
theorem t148002_ok : checkTreeNode 12 85 12 [2,1,11,8,7,6,0,0,10,4,5] [] [] t148002 = true := by
  decide +kernel
def t148001 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t148001_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,0,0,10,4,5] [11] [] t148001 = true := by
  decide +kernel
def t148000 : CertTree := (.conflictDup 3 5 8 10)
theorem t148000_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,0,10,11,4,5] [] [] t148000 = true := by
  decide +kernel
def t147999 : CertTree := (.conflictDup 3 6 6 8)
theorem t147999_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,11,10,0,4,5] [] [] t147999 = true := by
  decide +kernel
def t147998 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147998_ok : checkTreeNode 12 85 12 [2,1,11,8,7,6,0,10,0,4,5] [] [] t147998 = true := by
  decide +kernel
def t147997 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147997_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,0,10,0,4,5] [11] [] t147997 = true := by
  decide +kernel
def t147996 : CertTree := (.conflictDup 3 5 8 10)
theorem t147996_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,10,0,11,4,5] [] [] t147996 = true := by
  decide +kernel
def t147995 : CertTree := (.conflictDup 3 6 6 8)
theorem t147995_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,10,11,0,4,5] [] [] t147995 = true := by
  decide +kernel
def t147994 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t147994_ok : checkTreeNode 12 85 12 [2,1,11,8,7,6,10,0,0,4,5] [] [] t147994 = true := by
  decide +kernel
def t147993 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147993_ok : checkTreeNode 12 85 12 [2,1,0,8,7,6,10,0,0,4,5] [11] [] t147993 = true := by
  decide +kernel
def t147992 : CertTree := (.conflictDup 5 7 8 11)
theorem t147992_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,11,10,8,4,5] [] [] t147992 = true := by
  decide +kernel
def t147991 : CertTree := (.conflictDup 4 6 8 11)
theorem t147991_ok : checkTreeNode 12 85 12 [2,1,0,7,11,6,0,10,8,4,5] [] [] t147991 = true := by
  decide +kernel
def t147990 : CertTree := (.conflictDup 1 3 8 10)
theorem t147990_ok : checkTreeNode 12 85 12 [2,1,11,7,0,6,0,10,8,4,5] [] [] t147990 = true := by
  decide +kernel
def t147989 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t147989_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,0,10,8,4,5] [11] [] t147989 = true := by
  decide +kernel
def t147988 : CertTree := (.advance 8 10 t179925)
theorem t147988_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,10,11,8,4,5] [] [] t147988 = true := by
  dsimp only [t147988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179925_ok]
  decide +kernel
def t147987 : CertTree := (.conflictDup 4 6 8 11)
theorem t147987_ok : checkTreeNode 12 85 12 [2,1,0,7,11,6,10,0,8,4,5] [] [] t147987 = true := by
  decide +kernel
def t147986 : CertTree := (.conflictDup 1 3 8 10)
theorem t147986_ok : checkTreeNode 12 85 12 [2,1,11,7,0,6,10,0,8,4,5] [] [] t147986 = true := by
  decide +kernel
def t147985 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147985_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,10,0,8,4,5] [11] [] t147985 = true := by
  decide +kernel
def t147984 : CertTree := (.conflictDup 6 8 8 11)
theorem t147984_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,11,8,10,4,5] [] [] t147984 = true := by
  decide +kernel
def t147983 : CertTree := (.conflictDup 3 5 7 9)
theorem t147983_ok : checkTreeNode 12 85 12 [2,1,0,7,11,6,0,8,10,4,5] [] [] t147983 = true := by
  decide +kernel
def t147982 : CertTree := (.conflictDup 1 4 8 11)
theorem t147982_ok : checkTreeNode 12 85 12 [2,1,11,7,0,6,0,8,10,4,5] [] [] t147982 = true := by
  decide +kernel
def t147981 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t147981_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,0,8,10,4,5] [11] [] t147981 = true := by
  decide +kernel
def t147980 : CertTree := (.branch false t179922 [(2,t179923),(4,t179924)])
theorem t147980_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,10,8,11,4,5] [] [] t147980 = true := by
  dsimp only [t147980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179922_ok,t179923_ok,t179924_ok]
  decide +kernel
def t147979 : CertTree := (.conflictDup 3 5 6 8)
theorem t147979_ok : checkTreeNode 12 85 12 [2,1,0,7,11,6,10,8,0,4,5] [] [] t147979 = true := by
  decide +kernel
def t147978 : CertTree := (.conflictDup 2 4 6 8)
theorem t147978_ok : checkTreeNode 12 85 12 [2,1,11,7,0,6,10,8,0,4,5] [] [] t147978 = true := by
  decide +kernel
def t147977 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147977_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,10,8,0,4,5] [11] [] t147977 = true := by
  decide +kernel
def t147976 : CertTree := (.conflictDup 3 6 7 10)
theorem t147976_ok : checkTreeNode 12 85 12 [2,1,0,7,10,6,0,8,11,4,5] [] [] t147976 = true := by
  decide +kernel
def t147975 : CertTree := (.conflictDup 3 5 5 7)
theorem t147975_ok : checkTreeNode 12 85 12 [2,1,0,7,10,6,11,8,0,4,5] [] [] t147975 = true := by
  decide +kernel
def t147974 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147974_ok : checkTreeNode 12 85 12 [2,1,11,7,10,6,0,8,0,4,5] [] [] t147974 = true := by
  decide +kernel
def t147973 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147973_ok : checkTreeNode 12 85 12 [2,1,0,7,10,6,0,8,0,4,5] [11] [] t147973 = true := by
  decide +kernel
def t147972 : CertTree := (.branch false t179919 [(2,t179920),(4,t179921)])
theorem t147972_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,8,10,11,4,5] [] [] t147972 = true := by
  dsimp only [t147972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179919_ok,t179920_ok,t179921_ok]
  decide +kernel
def t147971 : CertTree := (.conflictDup 3 5 6 8)
theorem t147971_ok : checkTreeNode 12 85 12 [2,1,0,7,11,6,8,10,0,4,5] [] [] t147971 = true := by
  decide +kernel
def t147970 : CertTree := (.conflictDup 2 4 6 8)
theorem t147970_ok : checkTreeNode 12 85 12 [2,1,11,7,0,6,8,10,0,4,5] [] [] t147970 = true := by
  decide +kernel
def t147969 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147969_ok : checkTreeNode 12 85 12 [2,1,0,7,0,6,8,10,0,4,5] [11] [] t147969 = true := by
  decide +kernel
def t147968 : CertTree := (.branch false t179916 [(2,t179917),(7,t179918)])
theorem t147968_ok : checkTreeNode 12 85 12 [2,1,0,7,10,6,8,0,11,4,5] [] [] t147968 = true := by
  dsimp only [t147968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179916_ok,t179917_ok,t179918_ok]
  decide +kernel
def t147967 : CertTree := (.branch false t179913 [(2,t179914),(8,t179915)])
theorem t147967_ok : checkTreeNode 12 85 12 [2,1,0,7,10,6,8,11,0,4,5] [] [] t147967 = true := by
  dsimp only [t147967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179913_ok,t179914_ok,t179915_ok]
  decide +kernel
def t147966 : CertTree := (.conflictDup 0 3 5 7)
theorem t147966_ok : checkTreeNode 12 85 12 [2,1,11,7,10,6,8,0,0,4,5] [] [] t147966 = true := by
  decide +kernel
def t147965 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147965_ok : checkTreeNode 12 85 12 [2,1,0,7,10,6,8,0,0,4,5] [11] [] t147965 = true := by
  decide +kernel
def t147964 : CertTree := (.conflictDup 3 5 8 10)
theorem t147964_ok : checkTreeNode 12 85 12 [2,1,0,7,8,6,0,10,11,4,5] [] [] t147964 = true := by
  decide +kernel
def t147963 : CertTree := (.conflictDup 3 6 6 8)
theorem t147963_ok : checkTreeNode 12 85 12 [2,1,0,7,8,6,11,10,0,4,5] [] [] t147963 = true := by
  decide +kernel
def t147962 : CertTree := (.conflictDup 0 3 4 6)
theorem t147962_ok : checkTreeNode 12 85 12 [2,1,11,7,8,6,0,10,0,4,5] [] [] t147962 = true := by
  decide +kernel
def t147961 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147961_ok : checkTreeNode 12 85 12 [2,1,0,7,8,6,0,10,0,4,5] [11] [] t147961 = true := by
  decide +kernel
def t147960 : CertTree := (.conflictDup 3 5 8 10)
theorem t147960_ok : checkTreeNode 12 85 12 [2,1,0,7,8,6,10,0,11,4,5] [] [] t147960 = true := by
  decide +kernel
def t147959 : CertTree := (.conflictDup 3 6 6 8)
theorem t147959_ok : checkTreeNode 12 85 12 [2,1,0,7,8,6,10,11,0,4,5] [] [] t147959 = true := by
  decide +kernel
def t147958 : CertTree := (.conflictDup 0 3 4 6)
theorem t147958_ok : checkTreeNode 12 85 12 [2,1,11,7,8,6,10,0,0,4,5] [] [] t147958 = true := by
  decide +kernel
def t147957 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147957_ok : checkTreeNode 12 85 12 [2,1,0,7,8,6,10,0,0,4,5] [11] [] t147957 = true := by
  decide +kernel
def t147956 : CertTree := (.branch false t179909 [(2,t179910),(5,t179911),(7,t179912)])
theorem t147956_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,10,0,7,4,5] [] [] t147956 = true := by
  dsimp only [t147956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179909_ok,t179910_ok,t179911_ok,t179912_ok]
  decide +kernel
def t147955 : CertTree := (.conflictDup 5 7 8 11)
theorem t147955_ok : checkTreeNode 12 85 12 [2,1,0,0,6,11,8,7,10,4,5] [] [] t147955 = true := by
  decide +kernel
def t147954 : CertTree := (.conflictDup 3 5 7 9)
theorem t147954_ok : checkTreeNode 12 85 12 [2,1,0,11,6,0,8,7,10,4,5] [] [] t147954 = true := by
  decide +kernel
def t147953 : CertTree := (.conflictDup 0 3 8 10)
theorem t147953_ok : checkTreeNode 12 85 12 [2,1,11,0,6,0,8,7,10,4,5] [] [] t147953 = true := by
  decide +kernel
def t147952 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t147952_ok : checkTreeNode 12 85 12 [2,1,0,0,6,0,8,7,10,4,5] [11] [] t147952 = true := by
  decide +kernel
def t147951 : CertTree := (.conflictDup 6 8 8 10)
theorem t147951_ok : checkTreeNode 12 85 12 [2,1,0,0,6,10,8,7,11,4,5] [] [] t147951 = true := by
  decide +kernel
def t147950 : CertTree := (.branch false t179906 [(2,t179907),(8,t179908)])
theorem t147950_ok : checkTreeNode 12 85 12 [2,1,0,11,6,10,8,7,0,4,5] [] [] t147950 = true := by
  dsimp only [t147950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179906_ok,t179907_ok,t179908_ok]
  decide +kernel
def t147949 : CertTree := (.advance 1 3 t179905)
theorem t147949_ok : checkTreeNode 12 85 12 [2,1,11,0,6,10,8,7,0,4,5] [] [] t147949 = true := by
  dsimp only [t147949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179905_ok]
  decide +kernel
def t147948 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147948_ok : checkTreeNode 12 85 12 [2,1,0,0,6,10,8,7,0,4,5] [11] [] t147948 = true := by
  decide +kernel
def t147947 : CertTree := (.conflictDup 6 8 8 10)
theorem t147947_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,8,7,11,4,5] [] [] t147947 = true := by
  decide +kernel
def t147946 : CertTree := (.branch false t179902 [(2,t179903),(8,t179904)])
theorem t147946_ok : checkTreeNode 12 85 12 [2,1,0,10,6,11,8,7,0,4,5] [] [] t147946 = true := by
  dsimp only [t147946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179902_ok,t179903_ok,t179904_ok]
  decide +kernel
def t147945 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t147945_ok : checkTreeNode 12 85 12 [2,1,11,10,6,0,8,7,0,4,5] [] [] t147945 = true := by
  decide +kernel
def t147944 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t147944_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,8,7,0,4,5] [11] [] t147944 = true := by
  decide +kernel
def t147943 : CertTree := (.conflictDup 5 7 7 9)
theorem t147943_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,10,7,11,4,5] [] [] t147943 = true := by
  decide +kernel
def t147942 : CertTree := (.conflictDup 3 5 6 8)
theorem t147942_ok : checkTreeNode 12 85 12 [2,1,0,11,6,8,10,7,0,4,5] [] [] t147942 = true := by
  decide +kernel
def t147941 : CertTree := (.conflictDup 0 3 4 6)
theorem t147941_ok : checkTreeNode 12 85 12 [2,1,11,0,6,8,10,7,0,4,5] [] [] t147941 = true := by
  decide +kernel
def t147940 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147940_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,10,7,0,4,5] [11] [] t147940 = true := by
  decide +kernel
def t147939 : CertTree := (.branch false t179899 [(2,t179900),(6,t179901)])
theorem t147939_ok : checkTreeNode 12 85 12 [2,1,0,10,6,8,0,7,11,4,5] [] [] t147939 = true := by
  dsimp only [t147939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179899_ok,t179900_ok,t179901_ok]
  decide +kernel
def t147938 : CertTree := (.branch false t179896 [(2,t179897),(8,t179898)])
theorem t147938_ok : checkTreeNode 12 85 12 [2,1,0,10,6,8,11,7,0,4,5] [] [] t147938 = true := by
  dsimp only [t147938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179896_ok,t179897_ok,t179898_ok]
  decide +kernel
def t147937 : CertTree := (.conflictDup 0 3 4 6)
theorem t147937_ok : checkTreeNode 12 85 12 [2,1,11,10,6,8,0,7,0,4,5] [] [] t147937 = true := by
  decide +kernel
def t147936 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147936_ok : checkTreeNode 12 85 12 [2,1,0,10,6,8,0,7,0,4,5] [11] [] t147936 = true := by
  decide +kernel
def t147935 : CertTree := (.branch false t179893 [(2,t179894),(5,t179895)])
theorem t147935_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,10,7,11,4,5] [] [] t147935 = true := by
  dsimp only [t147935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179893_ok,t179894_ok,t179895_ok]
  decide +kernel
def t147934 : CertTree := (.conflictDup 4 6 6 8)
theorem t147934_ok : checkTreeNode 12 85 12 [2,1,0,8,6,11,10,7,0,4,5] [] [] t147934 = true := by
  decide +kernel
def t147933 : CertTree := (.conflictDup 0 3 3 5)
theorem t147933_ok : checkTreeNode 12 85 12 [2,1,11,8,6,0,10,7,0,4,5] [] [] t147933 = true := by
  decide +kernel
def t147932 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t147932_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,10,7,0,4,5] [11] [] t147932 = true := by
  decide +kernel
def t147931 : CertTree := (.branch false t179890 [(2,t179891),(6,t179892)])
theorem t147931_ok : checkTreeNode 12 85 12 [2,1,0,8,6,10,0,7,11,4,5] [] [] t147931 = true := by
  dsimp only [t147931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179890_ok,t179891_ok,t179892_ok]
  decide +kernel
def t147930 : CertTree := (.branch false t179887 [(2,t179888),(8,t179889)])
theorem t147930_ok : checkTreeNode 12 85 12 [2,1,0,8,6,10,11,7,0,4,5] [] [] t147930 = true := by
  dsimp only [t147930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179887_ok,t179888_ok,t179889_ok]
  decide +kernel
def t147929 : CertTree := (.conflictDup 0 3 3 5)
theorem t147929_ok : checkTreeNode 12 85 12 [2,1,11,8,6,10,0,7,0,4,5] [] [] t147929 = true := by
  decide +kernel
def t147928 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147928_ok : checkTreeNode 12 85 12 [2,1,0,8,6,10,0,7,0,4,5] [11] [] t147928 = true := by
  decide +kernel
def t108389 : CertTree := (.branch false t148021 [(2,t148022),(3,t148023),(6,t148024)])
theorem t108389_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,0,8,10,4,5] [] [] t108389 = true := by
  dsimp only [t108389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148021_ok,t148022_ok,t148023_ok,t148024_ok]
  decide +kernel
def t108388 : CertTree := (.branch false t148017 [(2,t148018),(3,t148019),(8,t148020)])
theorem t108388_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,10,8,0,4,5] [] [] t108388 = true := by
  dsimp only [t108388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148017_ok,t148018_ok,t148019_ok,t148020_ok]
  decide +kernel
def t108387 : CertTree := (.branch false t148013 [(2,t148014),(6,t148015),(8,t148016)])
theorem t108387_ok : checkTreeNode 12 85 11 [2,1,0,10,7,6,0,8,0,4,5] [] [] t108387 = true := by
  dsimp only [t108387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148013_ok,t148014_ok,t148015_ok,t148016_ok]
  decide +kernel
def t108386 : CertTree := (.conflictDup 0 3 4 6)
theorem t108386_ok : checkTreeNode 12 85 11 [2,1,10,0,7,6,0,8,0,4,5] [] [] t108386 = true := by
  decide +kernel
def t108385 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108385_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,0,8,0,4,5] [10] [] t108385 = true := by
  decide +kernel
def t108384 : CertTree := (.conflictDup 5 7 8 10)
theorem t108384_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,8,0,10,4,5] [] [] t108384 = true := by
  decide +kernel
def t108383 : CertTree := (.branch false t148009 [(2,t148010),(3,t148011),(8,t148012)])
theorem t108383_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,8,10,0,4,5] [] [] t108383 = true := by
  dsimp only [t108383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148009_ok,t148010_ok,t148011_ok,t148012_ok]
  decide +kernel
def t108382 : CertTree := (.branch false t148005 [(2,t148006),(7,t148007),(8,t148008)])
theorem t108382_ok : checkTreeNode 12 85 11 [2,1,0,10,7,6,8,0,0,4,5] [] [] t108382 = true := by
  dsimp only [t108382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148005_ok,t148006_ok,t148007_ok,t148008_ok]
  decide +kernel
def t108381 : CertTree := (.conflictDup 0 3 4 6)
theorem t108381_ok : checkTreeNode 12 85 11 [2,1,10,0,7,6,8,0,0,4,5] [] [] t108381 = true := by
  decide +kernel
def t108380 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t108380_ok : checkTreeNode 12 85 11 [2,1,0,0,7,6,8,0,0,4,5] [10] [] t108380 = true := by
  decide +kernel
def t108379 : CertTree := (.branch false t148001 [(2,t148002),(6,t148003),(7,t148004)])
theorem t108379_ok : checkTreeNode 12 85 11 [2,1,0,8,7,6,0,0,10,4,5] [] [] t108379 = true := by
  dsimp only [t108379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148001_ok,t148002_ok,t148003_ok,t148004_ok]
  decide +kernel
def t108378 : CertTree := (.branch false t147997 [(2,t147998),(6,t147999),(8,t148000)])
theorem t108378_ok : checkTreeNode 12 85 11 [2,1,0,8,7,6,0,10,0,4,5] [] [] t108378 = true := by
  dsimp only [t108378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147997_ok,t147998_ok,t147999_ok,t148000_ok]
  decide +kernel
def t108377 : CertTree := (.branch false t147993 [(2,t147994),(7,t147995),(8,t147996)])
theorem t108377_ok : checkTreeNode 12 85 11 [2,1,0,8,7,6,10,0,0,4,5] [] [] t108377 = true := by
  dsimp only [t108377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147993_ok,t147994_ok,t147995_ok,t147996_ok]
  decide +kernel
def t108376 : CertTree := (.conflictDup 0 3 4 6)
theorem t108376_ok : checkTreeNode 12 85 11 [2,1,10,8,7,6,0,0,0,4,5] [] [] t108376 = true := by
  decide +kernel
def t108375 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t108375_ok : checkTreeNode 12 85 11 [2,1,0,8,7,6,0,0,0,4,5] [10] [] t108375 = true := by
  decide +kernel
def t108374 : CertTree := (.branch false t147989 [(2,t147990),(4,t147991),(6,t147992)])
theorem t108374_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,0,10,8,4,5] [] [] t108374 = true := by
  dsimp only [t108374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147989_ok,t147990_ok,t147991_ok,t147992_ok]
  decide +kernel
def t108373 : CertTree := (.branch false t147985 [(2,t147986),(4,t147987),(7,t147988)])
theorem t108373_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,10,0,8,4,5] [] [] t108373 = true := by
  dsimp only [t108373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147985_ok,t147986_ok,t147987_ok,t147988_ok]
  decide +kernel
def t108372 : CertTree := (.conflictDup 3 5 8 11)
theorem t108372_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,0,0,8,4,5] [] [] t108372 = true := by
  decide +kernel
def t108371 : CertTree := (.conflictDup 2 4 8 11)
theorem t108371_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,0,0,8,4,5] [] [] t108371 = true := by
  decide +kernel
def t108370 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t108370_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,0,0,8,4,5] [10] [] t108370 = true := by
  decide +kernel
def t108369 : CertTree := (.branch false t147981 [(2,t147982),(4,t147983),(6,t147984)])
theorem t108369_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,0,8,10,4,5] [] [] t108369 = true := by
  dsimp only [t108369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147981_ok,t147982_ok,t147983_ok,t147984_ok]
  decide +kernel
def t108368 : CertTree := (.branch false t147977 [(2,t147978),(4,t147979),(8,t147980)])
theorem t108368_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,10,8,0,4,5] [] [] t108368 = true := by
  dsimp only [t108368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147977_ok,t147978_ok,t147979_ok,t147980_ok]
  decide +kernel
def t108367 : CertTree := (.branch false t147973 [(2,t147974),(6,t147975),(8,t147976)])
theorem t108367_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,0,8,0,4,5] [] [] t108367 = true := by
  dsimp only [t108367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147973_ok,t147974_ok,t147975_ok,t147976_ok]
  decide +kernel
def t108366 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t108366_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,0,8,0,4,5] [] [] t108366 = true := by
  decide +kernel
def t108365 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108365_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,0,8,0,4,5] [10] [] t108365 = true := by
  decide +kernel
def t108364 : CertTree := (.conflictDup 5 7 8 10)
theorem t108364_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,8,0,10,4,5] [] [] t108364 = true := by
  decide +kernel
def t108363 : CertTree := (.branch false t147969 [(2,t147970),(4,t147971),(8,t147972)])
theorem t108363_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,8,10,0,4,5] [] [] t108363 = true := by
  dsimp only [t108363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147969_ok,t147970_ok,t147971_ok,t147972_ok]
  decide +kernel
def t108362 : CertTree := (.branch false t147965 [(2,t147966),(7,t147967),(8,t147968)])
theorem t108362_ok : checkTreeNode 12 85 11 [2,1,0,7,10,6,8,0,0,4,5] [] [] t108362 = true := by
  dsimp only [t108362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147965_ok,t147966_ok,t147967_ok,t147968_ok]
  decide +kernel
def t108361 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t108361_ok : checkTreeNode 12 85 11 [2,1,10,7,0,6,8,0,0,4,5] [] [] t108361 = true := by
  decide +kernel
def t108360 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108360_ok : checkTreeNode 12 85 11 [2,1,0,7,0,6,8,0,0,4,5] [10] [] t108360 = true := by
  decide +kernel
def t108359 : CertTree := (.conflictDup 4 6 8 10)
theorem t108359_ok : checkTreeNode 12 85 11 [2,1,0,7,8,6,0,0,10,4,5] [] [] t108359 = true := by
  decide +kernel
def t108358 : CertTree := (.branch false t147961 [(2,t147962),(6,t147963),(8,t147964)])
theorem t108358_ok : checkTreeNode 12 85 11 [2,1,0,7,8,6,0,10,0,4,5] [] [] t108358 = true := by
  dsimp only [t108358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147961_ok,t147962_ok,t147963_ok,t147964_ok]
  decide +kernel
def t108357 : CertTree := (.branch false t147957 [(2,t147958),(7,t147959),(8,t147960)])
theorem t108357_ok : checkTreeNode 12 85 11 [2,1,0,7,8,6,10,0,0,4,5] [] [] t108357 = true := by
  dsimp only [t108357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147957_ok,t147958_ok,t147959_ok,t147960_ok]
  decide +kernel
def t108356 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t108356_ok : checkTreeNode 12 85 11 [2,1,10,7,8,6,0,0,0,4,5] [] [] t108356 = true := by
  decide +kernel
def t108355 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t108355_ok : checkTreeNode 12 85 11 [2,1,0,7,8,6,0,0,0,4,5] [10] [] t108355 = true := by
  decide +kernel
def t108354 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t108354_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,8,10,7,4,5] [] [] t108354 = true := by
  decide +kernel
def t108353 : CertTree := (.conflictDup 4 6 8 11)
theorem t108353_ok : checkTreeNode 12 85 11 [2,1,0,0,6,10,8,0,7,4,5] [] [] t108353 = true := by
  decide +kernel
def t108352 : CertTree := (.conflictDup 3 5 8 11)
theorem t108352_ok : checkTreeNode 12 85 11 [2,1,0,10,6,0,8,0,7,4,5] [] [] t108352 = true := by
  decide +kernel
def t108351 : CertTree := (.conflictDup 1 3 8 10)
theorem t108351_ok : checkTreeNode 12 85 11 [2,1,10,0,6,0,8,0,7,4,5] [] [] t108351 = true := by
  decide +kernel
def t108350 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t108350_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,8,0,7,4,5] [10] [] t108350 = true := by
  decide +kernel
def t108349 : CertTree := (.dual 10000 [(3333,p 0x89a318a1c318818c2),(3334,p 0x1e318c)] [])
theorem t108349_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,0,10,7,4,5] [] [] t108349 = true := by
  decide +kernel
def t108348 : CertTree := (.advance 8 10 t147956)
theorem t108348_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,10,0,7,4,5] [] [] t108348 = true := by
  dsimp only [t108348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147956_ok]
  decide +kernel
def t108347 : CertTree := (.conflictDup 4 6 8 11)
theorem t108347_ok : checkTreeNode 12 85 11 [2,1,0,8,6,10,0,0,7,4,5] [] [] t108347 = true := by
  decide +kernel
def t108346 : CertTree := (.conflictDup 1 3 8 10)
theorem t108346_ok : checkTreeNode 12 85 11 [2,1,10,8,6,0,0,0,7,4,5] [] [] t108346 = true := by
  decide +kernel
def t108345 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t108345_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,0,0,7,4,5] [10] [] t108345 = true := by
  decide +kernel
def t108344 : CertTree := (.branch false t147952 [(2,t147953),(3,t147954),(5,t147955)])
theorem t108344_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,8,7,10,4,5] [] [] t108344 = true := by
  dsimp only [t108344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147952_ok,t147953_ok,t147954_ok,t147955_ok]
  decide +kernel
def t108343 : CertTree := (.branch false t147948 [(2,t147949),(3,t147950),(8,t147951)])
theorem t108343_ok : checkTreeNode 12 85 11 [2,1,0,0,6,10,8,7,0,4,5] [] [] t108343 = true := by
  dsimp only [t108343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147948_ok,t147949_ok,t147950_ok,t147951_ok]
  decide +kernel
def t108342 : CertTree := (.branch false t147944 [(2,t147945),(5,t147946),(8,t147947)])
theorem t108342_ok : checkTreeNode 12 85 11 [2,1,0,10,6,0,8,7,0,4,5] [] [] t108342 = true := by
  dsimp only [t108342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147944_ok,t147945_ok,t147946_ok,t147947_ok]
  decide +kernel
def t108341 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t108341_ok : checkTreeNode 12 85 11 [2,1,10,0,6,0,8,7,0,4,5] [] [] t108341 = true := by
  decide +kernel
def t108340 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108340_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,8,7,0,4,5] [10] [] t108340 = true := by
  decide +kernel
def t108339 : CertTree := (.conflictDup 4 6 8 10)
theorem t108339_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,0,7,10,4,5] [] [] t108339 = true := by
  decide +kernel
def t108338 : CertTree := (.branch false t147940 [(2,t147941),(3,t147942),(8,t147943)])
theorem t108338_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,10,7,0,4,5] [] [] t108338 = true := by
  dsimp only [t108338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147940_ok,t147941_ok,t147942_ok,t147943_ok]
  decide +kernel
def t108337 : CertTree := (.branch false t147936 [(2,t147937),(6,t147938),(8,t147939)])
theorem t108337_ok : checkTreeNode 12 85 11 [2,1,0,10,6,8,0,7,0,4,5] [] [] t108337 = true := by
  dsimp only [t108337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147936_ok,t147937_ok,t147938_ok,t147939_ok]
  decide +kernel
def t108336 : CertTree := (.dual 2 [(1,p 0x14948739c2108),(1,p 0x739c2108)] [])
theorem t108336_ok : checkTreeNode 12 85 11 [2,1,10,0,6,8,0,7,0,4,5] [] [] t108336 = true := by
  decide +kernel
def t108335 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108335_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,0,7,0,4,5] [10] [] t108335 = true := by
  decide +kernel
def t108334 : CertTree := (.conflictDup 3 5 8 10)
theorem t108334_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,0,7,10,4,5] [] [] t108334 = true := by
  decide +kernel
def t108333 : CertTree := (.branch false t147932 [(2,t147933),(5,t147934),(8,t147935)])
theorem t108333_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,10,7,0,4,5] [] [] t108333 = true := by
  dsimp only [t108333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147932_ok,t147933_ok,t147934_ok,t147935_ok]
  decide +kernel
def t108332 : CertTree := (.branch false t147928 [(2,t147929),(6,t147930),(8,t147931)])
theorem t108332_ok : checkTreeNode 12 85 11 [2,1,0,8,6,10,0,7,0,4,5] [] [] t108332 = true := by
  dsimp only [t108332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147928_ok,t147929_ok,t147930_ok,t147931_ok]
  decide +kernel
def t108331 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t108331_ok : checkTreeNode 12 85 11 [2,1,10,8,6,0,0,7,0,4,5] [] [] t108331 = true := by
  decide +kernel
def t108330 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108330_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,0,7,0,4,5] [10] [] t108330 = true := by
  decide +kernel
def t70481 : CertTree := (.branch false t108385 [(2,t108386),(3,t108387),(6,t108388),(8,t108389)])
theorem t70481_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,0,8,0,4,5] [] [] t70481 = true := by
  dsimp only [t70481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108385_ok,t108386_ok,t108387_ok,t108388_ok,t108389_ok]
  decide +kernel
def t70480 : CertTree := (.branch false t108380 [(2,t108381),(3,t108382),(7,t108383),(8,t108384)])
theorem t70480_ok : checkTreeNode 12 85 10 [2,1,0,0,7,6,8,0,0,4,5] [] [] t70480 = true := by
  dsimp only [t70480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108380_ok,t108381_ok,t108382_ok,t108383_ok,t108384_ok]
  decide +kernel
def t70479 : CertTree := (.branch false t108375 [(2,t108376),(6,t108377),(7,t108378),(8,t108379)])
theorem t70479_ok : checkTreeNode 12 85 10 [2,1,0,8,7,6,0,0,0,4,5] [] [] t70479 = true := by
  dsimp only [t70479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108375_ok,t108376_ok,t108377_ok,t108378_ok,t108379_ok]
  decide +kernel
def t70478 : CertTree := (.branch false t108370 [(2,t108371),(4,t108372),(6,t108373),(7,t108374)])
theorem t70478_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,0,8,4,5] [] [] t70478 = true := by
  dsimp only [t70478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108370_ok,t108371_ok,t108372_ok,t108373_ok,t108374_ok]
  decide +kernel
def t70477 : CertTree := (.branch false t108365 [(2,t108366),(4,t108367),(6,t108368),(8,t108369)])
theorem t70477_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,0,8,0,4,5] [] [] t70477 = true := by
  dsimp only [t70477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108365_ok,t108366_ok,t108367_ok,t108368_ok,t108369_ok]
  decide +kernel
def t70476 : CertTree := (.branch false t108360 [(2,t108361),(4,t108362),(7,t108363),(8,t108364)])
theorem t70476_ok : checkTreeNode 12 85 10 [2,1,0,7,0,6,8,0,0,4,5] [] [] t70476 = true := by
  dsimp only [t70476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108360_ok,t108361_ok,t108362_ok,t108363_ok,t108364_ok]
  decide +kernel
def t70475 : CertTree := (.branch false t108355 [(2,t108356),(6,t108357),(7,t108358),(8,t108359)])
theorem t70475_ok : checkTreeNode 12 85 10 [2,1,0,7,8,6,0,0,0,4,5] [] [] t70475 = true := by
  dsimp only [t70475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108355_ok,t108356_ok,t108357_ok,t108358_ok,t108359_ok]
  decide +kernel
def t70474 : CertTree := (.branch false t108350 [(2,t108351),(3,t108352),(5,t108353),(7,t108354)])
theorem t70474_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,8,0,7,4,5] [] [] t70474 = true := by
  dsimp only [t70474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108350_ok,t108351_ok,t108352_ok,t108353_ok,t108354_ok]
  decide +kernel
def t70473 : CertTree := (.branch false t108345 [(2,t108346),(5,t108347),(6,t108348),(7,t108349)])
theorem t70473_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,0,7,4,5] [] [] t70473 = true := by
  dsimp only [t70473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108345_ok,t108346_ok,t108347_ok,t108348_ok,t108349_ok]
  decide +kernel
def t70472 : CertTree := (.branch false t108340 [(2,t108341),(3,t108342),(5,t108343),(8,t108344)])
theorem t70472_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,8,7,0,4,5] [] [] t70472 = true := by
  dsimp only [t70472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108340_ok,t108341_ok,t108342_ok,t108343_ok,t108344_ok]
  decide +kernel
def t70471 : CertTree := (.branch false t108335 [(2,t108336),(3,t108337),(6,t108338),(8,t108339)])
theorem t70471_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,7,0,4,5] [] [] t70471 = true := by
  dsimp only [t70471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108335_ok,t108336_ok,t108337_ok,t108338_ok,t108339_ok]
  decide +kernel
def t70470 : CertTree := (.branch false t108330 [(2,t108331),(5,t108332),(6,t108333),(8,t108334)])
theorem t70470_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,7,0,4,5] [] [] t70470 = true := by
  dsimp only [t70470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108330_ok,t108331_ok,t108332_ok,t108333_ok,t108334_ok]
  decide +kernel
def t37833 : CertTree := (.dual 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t37833_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,0,8,4,5] [] [] t37833 = true := by
  decide +kernel
def t37832 : CertTree := (.advance 9 11 t70481)
theorem t37832_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,8,0,4,5] [] [] t37832 = true := by
  dsimp only [t37832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70481_ok]
  decide +kernel
def t37831 : CertTree := (.advance 9 11 t70480)
theorem t37831_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,8,0,0,4,5] [] [] t37831 = true := by
  dsimp only [t37831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70480_ok]
  decide +kernel
def t37830 : CertTree := (.advance 9 11 t70479)
theorem t37830_ok : checkTreeNode 12 85 9 [2,1,0,8,7,6,0,0,0,4,5] [] [] t37830 = true := by
  dsimp only [t37830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70479_ok]
  decide +kernel
def t37829 : CertTree := (.conflictDup 1 3 9 11)
theorem t37829_ok : checkTreeNode 12 85 9 [2,1,8,0,7,6,0,0,0,4,5] [] [] t37829 = true := by
  decide +kernel
def t37828 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t37828_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,0,0,4,5] [8] [] t37828 = true := by
  decide +kernel
def t37827 : CertTree := (.advance 9 11 t70478)
theorem t37827_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,0,8,4,5] [] [] t37827 = true := by
  dsimp only [t37827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70478_ok]
  decide +kernel
def t37826 : CertTree := (.advance 9 11 t70477)
theorem t37826_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,8,0,4,5] [] [] t37826 = true := by
  dsimp only [t37826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70477_ok]
  decide +kernel
def t37825 : CertTree := (.advance 9 11 t70476)
theorem t37825_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,8,0,0,4,5] [] [] t37825 = true := by
  dsimp only [t37825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70476_ok]
  decide +kernel
def t37824 : CertTree := (.advance 9 11 t70475)
theorem t37824_ok : checkTreeNode 12 85 9 [2,1,0,7,8,6,0,0,0,4,5] [] [] t37824 = true := by
  dsimp only [t37824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70475_ok]
  decide +kernel
def t37823 : CertTree := (.conflictDup 1 3 9 11)
theorem t37823_ok : checkTreeNode 12 85 9 [2,1,8,7,0,6,0,0,0,4,5] [] [] t37823 = true := by
  decide +kernel
def t37822 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t37822_ok : checkTreeNode 12 85 9 [2,1,0,7,0,6,0,0,0,4,5] [8] [] t37822 = true := by
  decide +kernel
def t37821 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t37821_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,8,7,4,5] [] [] t37821 = true := by
  decide +kernel
def t37820 : CertTree := (.advance 9 11 t70474)
theorem t37820_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,8,0,7,4,5] [] [] t37820 = true := by
  dsimp only [t37820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70474_ok]
  decide +kernel
def t37819 : CertTree := (.dual 10000 [(1111,p 0x2a88e730d1c318818c2),(1111,p 0x2678e730b1c318818c2),(1111,p 0x2278e730b1c318818c2),(2223,p 0x44739c2108)] [])
theorem t37819_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,0,0,7,4,5] [] [] t37819 = true := by
  decide +kernel
def t37818 : CertTree := (.advance 9 11 t70473)
theorem t37818_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,0,0,7,4,5] [] [] t37818 = true := by
  dsimp only [t37818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70473_ok]
  decide +kernel
def t37817 : CertTree := (.conflictDup 1 3 9 11)
theorem t37817_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,0,0,7,4,5] [] [] t37817 = true := by
  decide +kernel
def t37816 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t37816_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,0,7,4,5] [8] [] t37816 = true := by
  decide +kernel
def t37815 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t37815_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,7,8,4,5] [] [] t37815 = true := by
  decide +kernel
def t37814 : CertTree := (.advance 9 11 t70472)
theorem t37814_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,8,7,0,4,5] [] [] t37814 = true := by
  dsimp only [t37814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70472_ok]
  decide +kernel
def t37813 : CertTree := (.advance 9 11 t70471)
theorem t37813_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,0,7,0,4,5] [] [] t37813 = true := by
  dsimp only [t37813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70471_ok]
  decide +kernel
def t37812 : CertTree := (.advance 9 11 t70470)
theorem t37812_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,0,7,0,4,5] [] [] t37812 = true := by
  dsimp only [t37812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70470_ok]
  decide +kernel
def t37811 : CertTree := (.conflictDup 1 3 9 11)
theorem t37811_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,0,7,0,4,5] [] [] t37811 = true := by
  decide +kernel
def t37810 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37810_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,7,0,4,5] [8] [] t37810 = true := by
  decide +kernel
def t19018 : CertTree := (.branch false t37828 [(2,t37829),(3,t37830),(6,t37831),(7,t37832),(8,t37833)])
theorem t19018_ok : checkTreeNode 12 85 8 [2,1,0,0,7,6,0,0,0,4,5] [] [] t19018 = true := by
  dsimp only [t19018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37828_ok,t37829_ok,t37830_ok,t37831_ok,t37832_ok,t37833_ok]
  decide +kernel
def t19017 : CertTree := (.branch false t37822 [(2,t37823),(4,t37824),(6,t37825),(7,t37826),(8,t37827)])
theorem t19017_ok : checkTreeNode 12 85 8 [2,1,0,7,0,6,0,0,0,4,5] [] [] t19017 = true := by
  dsimp only [t19017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37822_ok,t37823_ok,t37824_ok,t37825_ok,t37826_ok,t37827_ok]
  decide +kernel
def t19016 : CertTree := (.dual 10000 [(476,p 0x175d120e61e68841842082102),(476,p 0x174cf1ce61a48841842082102),(953,p 0x5d31ce71a2108),(476,p 0x5d11ce71a2108),(3809,p 0x111ce7162108)] [])
theorem t19016_ok : checkTreeNode 12 85 8 [2,1,7,0,0,6,0,0,0,4,5] [] [] t19016 = true := by
  decide +kernel
def t19015 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t19015_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,0,0,4,5] [7] [] t19015 = true := by
  decide +kernel
def t19014 : CertTree := (.branch false t37816 [(2,t37817),(3,t37818),(5,t37819),(6,t37820),(7,t37821)])
theorem t19014_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,0,7,4,5] [] [] t19014 = true := by
  dsimp only [t19014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37816_ok,t37817_ok,t37818_ok,t37819_ok,t37820_ok,t37821_ok]
  decide +kernel
def t19013 : CertTree := (.branch false t37810 [(2,t37811),(3,t37812),(5,t37813),(6,t37814),(8,t37815)])
theorem t19013_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,7,0,4,5] [] [] t19013 = true := by
  dsimp only [t19013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37810_ok,t37811_ok,t37812_ok,t37813_ok,t37814_ok,t37815_ok]
  decide +kernel
end Pure12L85
