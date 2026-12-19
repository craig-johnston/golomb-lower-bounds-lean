import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210255 : CertTree := (.conflictDup 3 5 8 10)
theorem t210255_ok : checkTreeNode 12 85 17 [1,5,8,16,2,10,11,9,15,3,4] [] [] t210255 = true := by
  decide +kernel
def t210254 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210254_ok : checkTreeNode 12 85 17 [1,5,8,0,2,10,11,9,15,3,4] [16] [] t210254 = true := by
  decide +kernel
def t210253 : CertTree := (.conflictDup 3 5 8 10)
theorem t210253_ok : checkTreeNode 12 85 17 [1,5,8,16,2,10,9,11,15,3,4] [] [] t210253 = true := by
  decide +kernel
def t210252 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210252_ok : checkTreeNode 12 85 17 [1,5,8,0,2,10,9,11,15,3,4] [16] [] t210252 = true := by
  decide +kernel
def t208393 : CertTree := (.branch false t210254 [(3,t210255)])
theorem t208393_ok : checkTreeNode 12 85 16 [1,5,8,0,2,10,11,9,15,3,4] [] [] t208393 = true := by
  dsimp only [t208393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210254_ok,t210255_ok]
  decide +kernel
def t208392 : CertTree := (.conflictDup 1 5 5 8)
theorem t208392_ok : checkTreeNode 12 85 16 [1,5,8,15,2,10,11,9,0,3,4] [] [] t208392 = true := by
  decide +kernel
def t208391 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208391_ok : checkTreeNode 12 85 16 [1,5,8,0,2,10,11,9,0,3,4] [15] [] t208391 = true := by
  decide +kernel
def t208390 : CertTree := (.branch false t210252 [(3,t210253)])
theorem t208390_ok : checkTreeNode 12 85 16 [1,5,8,0,2,10,9,11,15,3,4] [] [] t208390 = true := by
  dsimp only [t208390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210252_ok,t210253_ok]
  decide +kernel
def t208389 : CertTree := (.conflictDup 1 5 5 8)
theorem t208389_ok : checkTreeNode 12 85 16 [1,5,8,15,2,10,9,11,0,3,4] [] [] t208389 = true := by
  decide +kernel
def t208388 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208388_ok : checkTreeNode 12 85 16 [1,5,8,0,2,10,9,11,0,3,4] [15] [] t208388 = true := by
  decide +kernel
def t202100 : CertTree := (.conflictDup 3 6 8 11)
theorem t202100_ok : checkTreeNode 12 85 15 [1,5,12,11,2,8,0,9,14,3,4] [] [] t202100 = true := by
  decide +kernel
def t202099 : CertTree := (.conflictDup 2 4 6 8)
theorem t202099_ok : checkTreeNode 12 85 15 [1,5,12,11,2,8,14,9,0,3,4] [] [] t202099 = true := by
  decide +kernel
def t202098 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t202098_ok : checkTreeNode 12 85 15 [1,5,12,11,2,8,0,9,0,3,4] [14] [] t202098 = true := by
  decide +kernel
def t202097 : CertTree := (.branch false t208391 [(3,t208392),(8,t208393)])
theorem t202097_ok : checkTreeNode 12 85 15 [1,5,8,0,2,10,11,9,0,3,4] [] [] t202097 = true := by
  dsimp only [t202097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208391_ok,t208392_ok,t208393_ok]
  decide +kernel
def t202096 : CertTree := (.branch false t208388 [(3,t208389),(8,t208390)])
theorem t202096_ok : checkTreeNode 12 85 15 [1,5,8,0,2,10,9,11,0,3,4] [] [] t202096 = true := by
  dsimp only [t202096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208388_ok,t208389_ok,t208390_ok]
  decide +kernel
def t202070 : CertTree := (.conflictDup 4 6 7 11)
theorem t202070_ok : checkTreeNode 12 85 15 [1,5,0,2,11,14,9,10,8,4,3] [] [] t202070 = true := by
  decide +kernel
def t202069 : CertTree := (.conflictDup 0 4 7 10)
theorem t202069_ok : checkTreeNode 12 85 15 [1,5,14,2,11,0,9,10,8,4,3] [] [] t202069 = true := by
  decide +kernel
def t202068 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202068_ok : checkTreeNode 12 85 15 [1,5,0,2,11,0,9,10,8,4,3] [14] [] t202068 = true := by
  decide +kernel
def t202067 : CertTree := (.conflictDup 3 6 6 8)
theorem t202067_ok : checkTreeNode 12 85 15 [1,5,0,2,11,10,9,14,8,4,3] [] [] t202067 = true := by
  decide +kernel
def t202066 : CertTree := (.conflictDup 1 3 5 7)
theorem t202066_ok : checkTreeNode 12 85 15 [1,5,14,2,11,10,9,0,8,4,3] [] [] t202066 = true := by
  decide +kernel
def t202065 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202065_ok : checkTreeNode 12 85 15 [1,5,0,2,11,10,9,0,8,4,3] [14] [] t202065 = true := by
  decide +kernel
def t202064 : CertTree := (.conflictDup 3 6 7 9)
theorem t202064_ok : checkTreeNode 12 85 15 [1,5,0,2,11,9,10,14,8,4,3] [] [] t202064 = true := by
  decide +kernel
def t202063 : CertTree := (.conflictDup 1 3 5 7)
theorem t202063_ok : checkTreeNode 12 85 15 [1,5,14,2,11,9,10,0,8,4,3] [] [] t202063 = true := by
  decide +kernel
def t202062 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202062_ok : checkTreeNode 12 85 15 [1,5,0,2,11,9,10,0,8,4,3] [14] [] t202062 = true := by
  decide +kernel
def t187943 : CertTree := (.conflictDup 6 8 8 11)
theorem t187943_ok : checkTreeNode 12 85 14 [1,5,0,12,2,8,11,9,13,3,4] [] [] t187943 = true := by
  decide +kernel
def t187942 : CertTree := (.conflictDup 0 3 5 7)
theorem t187942_ok : checkTreeNode 12 85 14 [1,5,13,12,2,8,11,9,0,3,4] [] [] t187942 = true := by
  decide +kernel
def t187941 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187941_ok : checkTreeNode 12 85 14 [1,5,0,12,2,8,11,9,0,3,4] [13] [] t187941 = true := by
  decide +kernel
def t187940 : CertTree := (.conflictDup 6 8 8 11)
theorem t187940_ok : checkTreeNode 12 85 14 [1,5,12,0,2,8,11,9,13,3,4] [] [] t187940 = true := by
  decide +kernel
def t187939 : CertTree := (.conflictDup 1 4 4 8)
theorem t187939_ok : checkTreeNode 12 85 14 [1,5,12,13,2,8,11,9,0,3,4] [] [] t187939 = true := by
  decide +kernel
def t187938 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t187938_ok : checkTreeNode 12 85 14 [1,5,12,0,2,8,11,9,0,3,4] [13] [] t187938 = true := by
  decide +kernel
def t187937 : CertTree := (.branch false t202098 [(6,t202099),(8,t202100)])
theorem t187937_ok : checkTreeNode 12 85 14 [1,5,12,11,2,8,0,9,0,3,4] [] [] t187937 = true := by
  dsimp only [t187937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202098_ok,t202099_ok,t202100_ok]
  decide +kernel
def t187936 : CertTree := (.conflictDup 5 7 7 9)
theorem t187936_ok : checkTreeNode 12 85 14 [1,5,11,0,2,8,13,9,12,3,4] [] [] t187936 = true := by
  decide +kernel
def t187935 : CertTree := (.conflictDup 3 5 8 10)
theorem t187935_ok : checkTreeNode 12 85 14 [1,5,11,13,2,8,0,9,12,3,4] [] [] t187935 = true := by
  decide +kernel
def t187934 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t187934_ok : checkTreeNode 12 85 14 [1,5,11,0,2,8,0,9,12,3,4] [13] [] t187934 = true := by
  decide +kernel
def t187933 : CertTree := (.conflictDup 5 7 8 11)
theorem t187933_ok : checkTreeNode 12 85 14 [1,5,11,0,2,8,12,9,13,3,4] [] [] t187933 = true := by
  decide +kernel
def t187932 : CertTree := (.conflictDup 1 4 5 8)
theorem t187932_ok : checkTreeNode 12 85 14 [1,5,11,13,2,8,12,9,0,3,4] [] [] t187932 = true := by
  decide +kernel
def t187931 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t187931_ok : checkTreeNode 12 85 14 [1,5,11,0,2,8,12,9,0,3,4] [13] [] t187931 = true := by
  decide +kernel
def t187930 : CertTree := (.conflictDup 1 3 8 10)
theorem t187930_ok : checkTreeNode 12 85 14 [1,5,11,12,2,8,0,9,13,3,4] [] [] t187930 = true := by
  decide +kernel
def t187929 : CertTree := (.conflictDup 3 6 6 8)
theorem t187929_ok : checkTreeNode 12 85 14 [1,5,11,12,2,8,13,9,0,3,4] [] [] t187929 = true := by
  decide +kernel
def t187928 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t187928_ok : checkTreeNode 12 85 14 [1,5,11,12,2,8,0,9,0,3,4] [13] [] t187928 = true := by
  decide +kernel
def t187927 : CertTree := (.conflictDup 3 6 7 9)
theorem t187927_ok : checkTreeNode 12 85 14 [1,5,0,13,2,8,9,12,11,3,4] [] [] t187927 = true := by
  decide +kernel
def t187926 : CertTree := (.conflictDup 1 3 8 11)
theorem t187926_ok : checkTreeNode 12 85 14 [1,5,13,0,2,8,9,12,11,3,4] [] [] t187926 = true := by
  decide +kernel
def t187925 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t187925_ok : checkTreeNode 12 85 14 [1,5,0,0,2,8,9,12,11,3,4] [13] [] t187925 = true := by
  decide +kernel
def t187924 : CertTree := (.conflictDup 6 8 8 11)
theorem t187924_ok : checkTreeNode 12 85 14 [1,5,0,12,2,8,9,11,13,3,4] [] [] t187924 = true := by
  decide +kernel
def t187923 : CertTree := (.conflictDup 1 4 4 8)
theorem t187923_ok : checkTreeNode 12 85 14 [1,5,13,12,2,8,9,11,0,3,4] [] [] t187923 = true := by
  decide +kernel
def t187922 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187922_ok : checkTreeNode 12 85 14 [1,5,0,12,2,8,9,11,0,3,4] [13] [] t187922 = true := by
  decide +kernel
def t187921 : CertTree := (.conflictDup 4 7 7 11)
theorem t187921_ok : checkTreeNode 12 85 14 [1,5,0,8,2,13,12,9,11,3,4] [] [] t187921 = true := by
  decide +kernel
def t187920 : CertTree := (.conflictDup 1 3 8 11)
theorem t187920_ok : checkTreeNode 12 85 14 [1,5,13,8,2,0,12,9,11,3,4] [] [] t187920 = true := by
  decide +kernel
def t187919 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187919_ok : checkTreeNode 12 85 14 [1,5,0,8,2,0,12,9,11,3,4] [13] [] t187919 = true := by
  decide +kernel
def t187918 : CertTree := (.conflictDup 4 6 8 10)
theorem t187918_ok : checkTreeNode 12 85 14 [1,5,0,8,2,13,11,9,12,3,4] [] [] t187918 = true := by
  decide +kernel
def t187917 : CertTree := (.conflictDup 0 3 8 11)
theorem t187917_ok : checkTreeNode 12 85 14 [1,5,13,8,2,0,11,9,12,3,4] [] [] t187917 = true := by
  decide +kernel
def t187916 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187916_ok : checkTreeNode 12 85 14 [1,5,0,8,2,0,11,9,12,3,4] [13] [] t187916 = true := by
  decide +kernel
def t187915 : CertTree := (.conflictDup 6 8 8 11)
theorem t187915_ok : checkTreeNode 12 85 14 [1,5,0,8,2,12,11,9,13,3,4] [] [] t187915 = true := by
  decide +kernel
def t187914 : CertTree := (.conflictDup 2 5 5 7)
theorem t187914_ok : checkTreeNode 12 85 14 [1,5,13,8,2,12,11,9,0,3,4] [] [] t187914 = true := by
  decide +kernel
def t187913 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187913_ok : checkTreeNode 12 85 14 [1,5,0,8,2,12,11,9,0,3,4] [13] [] t187913 = true := by
  decide +kernel
def t187912 : CertTree := (.conflictDup 3 6 7 9)
theorem t187912_ok : checkTreeNode 12 85 14 [1,5,0,8,2,13,9,12,11,3,4] [] [] t187912 = true := by
  decide +kernel
def t187911 : CertTree := (.conflictDup 1 3 8 11)
theorem t187911_ok : checkTreeNode 12 85 14 [1,5,13,8,2,0,9,12,11,3,4] [] [] t187911 = true := by
  decide +kernel
def t187910 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187910_ok : checkTreeNode 12 85 14 [1,5,0,8,2,0,9,12,11,3,4] [13] [] t187910 = true := by
  decide +kernel
def t187909 : CertTree := (.conflictDup 4 6 8 10)
theorem t187909_ok : checkTreeNode 12 85 14 [1,5,0,8,2,13,9,11,12,3,4] [] [] t187909 = true := by
  decide +kernel
def t187908 : CertTree := (.conflictDup 0 3 8 11)
theorem t187908_ok : checkTreeNode 12 85 14 [1,5,13,8,2,0,9,11,12,3,4] [] [] t187908 = true := by
  decide +kernel
def t187907 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187907_ok : checkTreeNode 12 85 14 [1,5,0,8,2,0,9,11,12,3,4] [13] [] t187907 = true := by
  decide +kernel
def t187906 : CertTree := (.conflictDup 6 8 8 11)
theorem t187906_ok : checkTreeNode 12 85 14 [1,5,0,8,2,12,9,11,13,3,4] [] [] t187906 = true := by
  decide +kernel
def t187905 : CertTree := (.conflictDup 2 4 5 7)
theorem t187905_ok : checkTreeNode 12 85 14 [1,5,13,8,2,12,9,11,0,3,4] [] [] t187905 = true := by
  decide +kernel
def t187904 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187904_ok : checkTreeNode 12 85 14 [1,5,0,8,2,12,9,11,0,3,4] [13] [] t187904 = true := by
  decide +kernel
def t187903 : CertTree := (.advance 0 3 t202097)
theorem t187903_ok : checkTreeNode 12 85 14 [1,5,8,0,2,10,11,9,0,3,4] [] [] t187903 = true := by
  dsimp only [t187903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202097_ok]
  decide +kernel
def t187902 : CertTree := (.advance 0 3 t202096)
theorem t187902_ok : checkTreeNode 12 85 14 [1,5,8,0,2,10,9,11,0,3,4] [] [] t187902 = true := by
  dsimp only [t187902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202096_ok]
  decide +kernel
def t187803 : CertTree := (.conflictDup 3 5 8 11)
theorem t187803_ok : checkTreeNode 12 85 14 [1,5,0,2,13,11,9,10,8,4,3] [] [] t187803 = true := by
  decide +kernel
def t187802 : CertTree := (.conflictDup 2 4 8 11)
theorem t187802_ok : checkTreeNode 12 85 14 [1,5,13,2,0,11,9,10,8,4,3] [] [] t187802 = true := by
  decide +kernel
def t187801 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187801_ok : checkTreeNode 12 85 14 [1,5,0,2,0,11,9,10,8,4,3] [13] [] t187801 = true := by
  decide +kernel
def t187800 : CertTree := (.branch false t202068 [(2,t202069),(5,t202070)])
theorem t187800_ok : checkTreeNode 12 85 14 [1,5,0,2,11,0,9,10,8,4,3] [] [] t187800 = true := by
  dsimp only [t187800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202068_ok,t202069_ok,t202070_ok]
  decide +kernel
def t187799 : CertTree := (.branch false t202065 [(2,t202066),(7,t202067)])
theorem t187799_ok : checkTreeNode 12 85 14 [1,5,0,2,11,10,9,0,8,4,3] [] [] t187799 = true := by
  dsimp only [t187799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202065_ok,t202066_ok,t202067_ok]
  decide +kernel
def t187798 : CertTree := (.conflictDup 3 5 8 11)
theorem t187798_ok : checkTreeNode 12 85 14 [1,5,0,2,13,9,11,10,8,4,3] [] [] t187798 = true := by
  decide +kernel
def t187797 : CertTree := (.conflictDup 2 4 8 11)
theorem t187797_ok : checkTreeNode 12 85 14 [1,5,13,2,0,9,11,10,8,4,3] [] [] t187797 = true := by
  decide +kernel
def t187796 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187796_ok : checkTreeNode 12 85 14 [1,5,0,2,0,9,11,10,8,4,3] [13] [] t187796 = true := by
  decide +kernel
def t187795 : CertTree := (.branch false t202062 [(2,t202063),(7,t202064)])
theorem t187795_ok : checkTreeNode 12 85 14 [1,5,0,2,11,9,10,0,8,4,3] [] [] t187795 = true := by
  dsimp only [t187795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202062_ok,t202063_ok,t202064_ok]
  decide +kernel
def t160675 : CertTree := (.conflictDup 5 7 7 9)
theorem t160675_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,12,9,11,3,4] [] [] t160675 = true := by
  decide +kernel
def t160674 : CertTree := (.conflictDup 3 5 8 10)
theorem t160674_ok : checkTreeNode 12 85 13 [1,5,0,12,2,8,0,9,11,3,4] [] [] t160674 = true := by
  decide +kernel
def t160673 : CertTree := (.conflictDup 0 3 8 11)
theorem t160673_ok : checkTreeNode 12 85 13 [1,5,12,0,2,8,0,9,11,3,4] [] [] t160673 = true := by
  decide +kernel
def t160672 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160672_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,0,9,11,3,4] [12] [] t160672 = true := by
  decide +kernel
def t160671 : CertTree := (.conflictDup 5 7 8 11)
theorem t160671_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,11,9,12,3,4] [] [] t160671 = true := by
  decide +kernel
def t160670 : CertTree := (.branch false t187941 [(2,t187942),(8,t187943)])
theorem t160670_ok : checkTreeNode 12 85 13 [1,5,0,12,2,8,11,9,0,3,4] [] [] t160670 = true := by
  dsimp only [t160670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187941_ok,t187942_ok,t187943_ok]
  decide +kernel
def t160669 : CertTree := (.branch false t187938 [(3,t187939),(8,t187940)])
theorem t160669_ok : checkTreeNode 12 85 13 [1,5,12,0,2,8,11,9,0,3,4] [] [] t160669 = true := by
  dsimp only [t160669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187938_ok,t187939_ok,t187940_ok]
  decide +kernel
def t160668 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160668_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,11,9,0,3,4] [12] [] t160668 = true := by
  decide +kernel
def t160667 : CertTree := (.conflictDup 3 6 7 9)
theorem t160667_ok : checkTreeNode 12 85 13 [1,5,0,11,2,8,0,9,12,3,4] [] [] t160667 = true := by
  decide +kernel
def t160666 : CertTree := (.conflictDup 3 6 6 8)
theorem t160666_ok : checkTreeNode 12 85 13 [1,5,0,11,2,8,12,9,0,3,4] [] [] t160666 = true := by
  decide +kernel
def t160665 : CertTree := (.advance 3 5 t187937)
theorem t160665_ok : checkTreeNode 12 85 13 [1,5,12,11,2,8,0,9,0,3,4] [] [] t160665 = true := by
  dsimp only [t160665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187937_ok]
  decide +kernel
def t160664 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160664_ok : checkTreeNode 12 85 13 [1,5,0,11,2,8,0,9,0,3,4] [12] [] t160664 = true := by
  decide +kernel
def t160663 : CertTree := (.branch false t187934 [(3,t187935),(6,t187936)])
theorem t160663_ok : checkTreeNode 12 85 13 [1,5,11,0,2,8,0,9,12,3,4] [] [] t160663 = true := by
  dsimp only [t160663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187934_ok,t187935_ok,t187936_ok]
  decide +kernel
def t160662 : CertTree := (.branch false t187931 [(3,t187932),(8,t187933)])
theorem t160662_ok : checkTreeNode 12 85 13 [1,5,11,0,2,8,12,9,0,3,4] [] [] t160662 = true := by
  dsimp only [t160662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187931_ok,t187932_ok,t187933_ok]
  decide +kernel
def t160661 : CertTree := (.branch false t187928 [(6,t187929),(8,t187930)])
theorem t160661_ok : checkTreeNode 12 85 13 [1,5,11,12,2,8,0,9,0,3,4] [] [] t160661 = true := by
  dsimp only [t160661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187928_ok,t187929_ok,t187930_ok]
  decide +kernel
def t160660 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t160660_ok : checkTreeNode 12 85 13 [1,5,11,0,2,8,0,9,0,3,4] [12] [] t160660 = true := by
  decide +kernel
def t160659 : CertTree := (.branch false t187925 [(2,t187926),(3,t187927)])
theorem t160659_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,9,12,11,3,4] [] [] t160659 = true := by
  dsimp only [t160659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187925_ok,t187926_ok,t187927_ok]
  decide +kernel
def t160658 : CertTree := (.conflictDup 3 5 8 10)
theorem t160658_ok : checkTreeNode 12 85 13 [1,5,0,12,2,8,9,0,11,3,4] [] [] t160658 = true := by
  decide +kernel
def t160657 : CertTree := (.conflictDup 0 3 8 11)
theorem t160657_ok : checkTreeNode 12 85 13 [1,5,12,0,2,8,9,0,11,3,4] [] [] t160657 = true := by
  decide +kernel
def t160656 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t160656_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,9,0,11,3,4] [12] [] t160656 = true := by
  decide +kernel
def t160655 : CertTree := (.conflictDup 4 7 8 11)
theorem t160655_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,9,11,12,3,4] [] [] t160655 = true := by
  decide +kernel
def t160654 : CertTree := (.branch false t187922 [(2,t187923),(8,t187924)])
theorem t160654_ok : checkTreeNode 12 85 13 [1,5,0,12,2,8,9,11,0,3,4] [] [] t160654 = true := by
  dsimp only [t160654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187922_ok,t187923_ok,t187924_ok]
  decide +kernel
def t160653 : CertTree := (.conflictDup 1 3 5 7)
theorem t160653_ok : checkTreeNode 12 85 13 [1,5,12,0,2,8,9,11,0,3,4] [] [] t160653 = true := by
  decide +kernel
def t160652 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160652_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,9,11,0,3,4] [12] [] t160652 = true := by
  decide +kernel
def t160651 : CertTree := (.conflictDup 4 7 8 11)
theorem t160651_ok : checkTreeNode 12 85 13 [1,5,0,11,2,8,9,0,12,3,4] [] [] t160651 = true := by
  decide +kernel
def t160650 : CertTree := (.conflictDup 3 6 6 8)
theorem t160650_ok : checkTreeNode 12 85 13 [1,5,0,11,2,8,9,12,0,3,4] [] [] t160650 = true := by
  decide +kernel
def t160649 : CertTree := (.conflictDup 1 3 5 7)
theorem t160649_ok : checkTreeNode 12 85 13 [1,5,12,11,2,8,9,0,0,3,4] [] [] t160649 = true := by
  decide +kernel
def t160648 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t160648_ok : checkTreeNode 12 85 13 [1,5,0,11,2,8,9,0,0,3,4] [12] [] t160648 = true := by
  decide +kernel
def t160647 : CertTree := (.branch false t187919 [(2,t187920),(5,t187921)])
theorem t160647_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,12,9,11,3,4] [] [] t160647 = true := by
  dsimp only [t160647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187919_ok,t187920_ok,t187921_ok]
  decide +kernel
def t160646 : CertTree := (.conflictDup 4 6 8 10)
theorem t160646_ok : checkTreeNode 12 85 13 [1,5,0,8,2,12,0,9,11,3,4] [] [] t160646 = true := by
  decide +kernel
def t160645 : CertTree := (.conflictDup 0 3 8 11)
theorem t160645_ok : checkTreeNode 12 85 13 [1,5,12,8,2,0,0,9,11,3,4] [] [] t160645 = true := by
  decide +kernel
def t160644 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160644_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,0,9,11,3,4] [12] [] t160644 = true := by
  decide +kernel
def t160643 : CertTree := (.branch false t187916 [(2,t187917),(5,t187918)])
theorem t160643_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,11,9,12,3,4] [] [] t160643 = true := by
  dsimp only [t160643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187916_ok,t187917_ok,t187918_ok]
  decide +kernel
def t160642 : CertTree := (.branch false t187913 [(2,t187914),(8,t187915)])
theorem t160642_ok : checkTreeNode 12 85 13 [1,5,0,8,2,12,11,9,0,3,4] [] [] t160642 = true := by
  dsimp only [t160642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187913_ok,t187914_ok,t187915_ok]
  decide +kernel
def t160641 : CertTree := (.conflictDup 2 4 6 8)
theorem t160641_ok : checkTreeNode 12 85 13 [1,5,12,8,2,0,11,9,0,3,4] [] [] t160641 = true := by
  decide +kernel
def t160640 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t160640_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,11,9,0,3,4] [12] [] t160640 = true := by
  decide +kernel
def t160639 : CertTree := (.conflictDup 3 6 7 9)
theorem t160639_ok : checkTreeNode 12 85 13 [1,5,0,8,2,11,0,9,12,3,4] [] [] t160639 = true := by
  decide +kernel
def t160638 : CertTree := (.conflictDup 3 6 6 8)
theorem t160638_ok : checkTreeNode 12 85 13 [1,5,0,8,2,11,12,9,0,3,4] [] [] t160638 = true := by
  decide +kernel
def t160637 : CertTree := (.dual 9998 [(833,p 0x5cb4a0a90730839439c8),(1667,p 0xa4a439ce),(833,p 0x39ce)] [])
theorem t160637_ok : checkTreeNode 12 85 13 [1,5,12,8,2,11,0,9,0,3,4] [] [] t160637 = true := by
  decide +kernel
def t160636 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160636_ok : checkTreeNode 12 85 13 [1,5,0,8,2,11,0,9,0,3,4] [12] [] t160636 = true := by
  decide +kernel
def t160635 : CertTree := (.branch false t187910 [(2,t187911),(5,t187912)])
theorem t160635_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,9,12,11,3,4] [] [] t160635 = true := by
  dsimp only [t160635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187910_ok,t187911_ok,t187912_ok]
  decide +kernel
def t160634 : CertTree := (.conflictDup 4 6 8 10)
theorem t160634_ok : checkTreeNode 12 85 13 [1,5,0,8,2,12,9,0,11,3,4] [] [] t160634 = true := by
  decide +kernel
def t160633 : CertTree := (.conflictDup 0 3 8 11)
theorem t160633_ok : checkTreeNode 12 85 13 [1,5,12,8,2,0,9,0,11,3,4] [] [] t160633 = true := by
  decide +kernel
def t160632 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160632_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,9,0,11,3,4] [12] [] t160632 = true := by
  decide +kernel
def t160631 : CertTree := (.branch false t187907 [(2,t187908),(5,t187909)])
theorem t160631_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,9,11,12,3,4] [] [] t160631 = true := by
  dsimp only [t160631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187907_ok,t187908_ok,t187909_ok]
  decide +kernel
def t160630 : CertTree := (.branch false t187904 [(2,t187905),(8,t187906)])
theorem t160630_ok : checkTreeNode 12 85 13 [1,5,0,8,2,12,9,11,0,3,4] [] [] t160630 = true := by
  dsimp only [t160630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187904_ok,t187905_ok,t187906_ok]
  decide +kernel
def t160629 : CertTree := (.conflictDup 2 4 6 8)
theorem t160629_ok : checkTreeNode 12 85 13 [1,5,12,8,2,0,9,11,0,3,4] [] [] t160629 = true := by
  decide +kernel
def t160628 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t160628_ok : checkTreeNode 12 85 13 [1,5,0,8,2,0,9,11,0,3,4] [12] [] t160628 = true := by
  decide +kernel
def t160627 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t160627_ok : checkTreeNode 12 85 13 [1,5,0,8,2,11,9,0,12,3,4] [] [] t160627 = true := by
  decide +kernel
def t160626 : CertTree := (.conflictDup 3 6 6 8)
theorem t160626_ok : checkTreeNode 12 85 13 [1,5,0,8,2,11,9,12,0,3,4] [] [] t160626 = true := by
  decide +kernel
def t160625 : CertTree := (.conflictDup 2 4 5 7)
theorem t160625_ok : checkTreeNode 12 85 13 [1,5,12,8,2,11,9,0,0,3,4] [] [] t160625 = true := by
  decide +kernel
def t160624 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t160624_ok : checkTreeNode 12 85 13 [1,5,0,8,2,11,9,0,0,3,4] [12] [] t160624 = true := by
  decide +kernel
def t160623 : CertTree := (.advance 1 3 t187903)
theorem t160623_ok : checkTreeNode 12 85 13 [1,5,8,0,2,10,11,9,0,3,4] [] [] t160623 = true := by
  dsimp only [t160623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187903_ok]
  decide +kernel
def t160622 : CertTree := (.advance 1 3 t187902)
theorem t160622_ok : checkTreeNode 12 85 13 [1,5,8,0,2,10,9,11,0,3,4] [] [] t160622 = true := by
  dsimp only [t160622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187902_ok]
  decide +kernel
def t160423 : CertTree := (.branch false t187801 [(2,t187802),(4,t187803)])
theorem t160423_ok : checkTreeNode 12 85 13 [1,5,0,2,0,11,9,10,8,4,3] [] [] t160423 = true := by
  dsimp only [t160423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187801_ok,t187802_ok,t187803_ok]
  decide +kernel
def t160422 : CertTree := (.advance 3 5 t187800)
theorem t160422_ok : checkTreeNode 12 85 13 [1,5,0,2,11,0,9,10,8,4,3] [] [] t160422 = true := by
  dsimp only [t160422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187800_ok]
  decide +kernel
def t160421 : CertTree := (.advance 3 5 t187799)
theorem t160421_ok : checkTreeNode 12 85 13 [1,5,0,2,11,10,9,0,8,4,3] [] [] t160421 = true := by
  dsimp only [t160421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187799_ok]
  decide +kernel
def t160420 : CertTree := (.branch false t187796 [(2,t187797),(4,t187798)])
theorem t160420_ok : checkTreeNode 12 85 13 [1,5,0,2,0,9,11,10,8,4,3] [] [] t160420 = true := by
  dsimp only [t160420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187796_ok,t187797_ok,t187798_ok]
  decide +kernel
def t160419 : CertTree := (.advance 3 5 t187795)
theorem t160419_ok : checkTreeNode 12 85 13 [1,5,0,2,11,9,10,0,8,4,3] [] [] t160419 = true := by
  dsimp only [t160419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187795_ok]
  decide +kernel
def t122360 : CertTree := (.branch false t160672 [(2,t160673),(3,t160674),(6,t160675)])
theorem t122360_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,0,9,11,3,4] [] [] t122360 = true := by
  dsimp only [t122360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160672_ok,t160673_ok,t160674_ok,t160675_ok]
  decide +kernel
def t122359 : CertTree := (.branch false t160668 [(2,t160669),(3,t160670),(8,t160671)])
theorem t122359_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,11,9,0,3,4] [] [] t122359 = true := by
  dsimp only [t122359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160668_ok,t160669_ok,t160670_ok,t160671_ok]
  decide +kernel
def t122358 : CertTree := (.branch false t160664 [(2,t160665),(6,t160666),(8,t160667)])
theorem t122358_ok : checkTreeNode 12 85 12 [1,5,0,11,2,8,0,9,0,3,4] [] [] t122358 = true := by
  dsimp only [t122358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160664_ok,t160665_ok,t160666_ok,t160667_ok]
  decide +kernel
def t122357 : CertTree := (.branch false t160660 [(3,t160661),(6,t160662),(8,t160663)])
theorem t122357_ok : checkTreeNode 12 85 12 [1,5,11,0,2,8,0,9,0,3,4] [] [] t122357 = true := by
  dsimp only [t122357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160660_ok,t160661_ok,t160662_ok,t160663_ok]
  decide +kernel
def t122356 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122356_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,0,9,0,3,4] [11] [] t122356 = true := by
  decide +kernel
def t122355 : CertTree := (.branch false t160656 [(2,t160657),(3,t160658),(7,t160659)])
theorem t122355_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,9,0,11,3,4] [] [] t122355 = true := by
  dsimp only [t122355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160656_ok,t160657_ok,t160658_ok,t160659_ok]
  decide +kernel
def t122354 : CertTree := (.branch false t160652 [(2,t160653),(3,t160654),(8,t160655)])
theorem t122354_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,9,11,0,3,4] [] [] t122354 = true := by
  dsimp only [t122354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160652_ok,t160653_ok,t160654_ok,t160655_ok]
  decide +kernel
def t122353 : CertTree := (.branch false t160648 [(2,t160649),(7,t160650),(8,t160651)])
theorem t122353_ok : checkTreeNode 12 85 12 [1,5,0,11,2,8,9,0,0,3,4] [] [] t122353 = true := by
  dsimp only [t122353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160648_ok,t160649_ok,t160650_ok,t160651_ok]
  decide +kernel
def t122352 : CertTree := (.conflictDup 0 3 5 7)
theorem t122352_ok : checkTreeNode 12 85 12 [1,5,11,0,2,8,9,0,0,3,4] [] [] t122352 = true := by
  decide +kernel
def t122351 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t122351_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,9,0,0,3,4] [11] [] t122351 = true := by
  decide +kernel
def t122350 : CertTree := (.branch false t160644 [(2,t160645),(5,t160646),(6,t160647)])
theorem t122350_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,0,9,11,3,4] [] [] t122350 = true := by
  dsimp only [t122350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160644_ok,t160645_ok,t160646_ok,t160647_ok]
  decide +kernel
def t122349 : CertTree := (.branch false t160640 [(2,t160641),(5,t160642),(8,t160643)])
theorem t122349_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,11,9,0,3,4] [] [] t122349 = true := by
  dsimp only [t122349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160640_ok,t160641_ok,t160642_ok,t160643_ok]
  decide +kernel
def t122348 : CertTree := (.branch false t160636 [(2,t160637),(6,t160638),(8,t160639)])
theorem t122348_ok : checkTreeNode 12 85 12 [1,5,0,8,2,11,0,9,0,3,4] [] [] t122348 = true := by
  dsimp only [t122348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160636_ok,t160637_ok,t160638_ok,t160639_ok]
  decide +kernel
def t122347 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t122347_ok : checkTreeNode 12 85 12 [1,5,11,8,2,0,0,9,0,3,4] [] [] t122347 = true := by
  decide +kernel
def t122346 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122346_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,0,9,0,3,4] [11] [] t122346 = true := by
  decide +kernel
def t122345 : CertTree := (.branch false t160632 [(2,t160633),(5,t160634),(7,t160635)])
theorem t122345_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,9,0,11,3,4] [] [] t122345 = true := by
  dsimp only [t122345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160632_ok,t160633_ok,t160634_ok,t160635_ok]
  decide +kernel
def t122344 : CertTree := (.branch false t160628 [(2,t160629),(5,t160630),(8,t160631)])
theorem t122344_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,9,11,0,3,4] [] [] t122344 = true := by
  dsimp only [t122344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160628_ok,t160629_ok,t160630_ok,t160631_ok]
  decide +kernel
def t122343 : CertTree := (.branch false t160624 [(2,t160625),(7,t160626),(8,t160627)])
theorem t122343_ok : checkTreeNode 12 85 12 [1,5,0,8,2,11,9,0,0,3,4] [] [] t122343 = true := by
  dsimp only [t122343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160624_ok,t160625_ok,t160626_ok,t160627_ok]
  decide +kernel
def t122342 : CertTree := (.dual 33 [(1,p 0x175ca41c89062873103186),(1,p 0xbae4a0e4473143988),(2,p 0xbae4a0e4473143188),(1,p 0xba6420e3c73143188)] [])
theorem t122342_ok : checkTreeNode 12 85 12 [1,5,11,8,2,0,9,0,0,3,4] [] [] t122342 = true := by
  decide +kernel
def t122341 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122341_ok : checkTreeNode 12 85 12 [1,5,0,8,2,0,9,0,0,3,4] [11] [] t122341 = true := by
  decide +kernel
def t122340 : CertTree := (.conflictDup 0 3 8 10)
theorem t122340_ok : checkTreeNode 12 85 12 [1,5,8,0,2,0,10,9,11,3,4] [] [] t122340 = true := by
  decide +kernel
def t122339 : CertTree := (.conflictDup 1 3 4 6)
theorem t122339_ok : checkTreeNode 12 85 12 [1,5,8,0,2,11,10,9,0,3,4] [] [] t122339 = true := by
  decide +kernel
def t122338 : CertTree := (.conflictDup 2 4 6 8)
theorem t122338_ok : checkTreeNode 12 85 12 [1,5,8,11,2,0,10,9,0,3,4] [] [] t122338 = true := by
  decide +kernel
def t122337 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122337_ok : checkTreeNode 12 85 12 [1,5,8,0,2,0,10,9,0,3,4] [11] [] t122337 = true := by
  decide +kernel
def t122336 : CertTree := (.conflictDup 0 3 8 10)
theorem t122336_ok : checkTreeNode 12 85 12 [1,5,8,0,2,10,0,9,11,3,4] [] [] t122336 = true := by
  decide +kernel
def t122335 : CertTree := (.advance 4 6 t160623)
theorem t122335_ok : checkTreeNode 12 85 12 [1,5,8,0,2,10,11,9,0,3,4] [] [] t122335 = true := by
  dsimp only [t122335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160623_ok]
  decide +kernel
def t122334 : CertTree := (.conflictDup 1 3 3 5)
theorem t122334_ok : checkTreeNode 12 85 12 [1,5,8,11,2,10,0,9,0,3,4] [] [] t122334 = true := by
  decide +kernel
def t122333 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t122333_ok : checkTreeNode 12 85 12 [1,5,8,0,2,10,0,9,0,3,4] [11] [] t122333 = true := by
  decide +kernel
def t122332 : CertTree := (.conflictDup 0 3 8 10)
theorem t122332_ok : checkTreeNode 12 85 12 [1,5,8,0,2,0,9,10,11,3,4] [] [] t122332 = true := by
  decide +kernel
def t122331 : CertTree := (.conflictDup 1 3 4 6)
theorem t122331_ok : checkTreeNode 12 85 12 [1,5,8,0,2,11,9,10,0,3,4] [] [] t122331 = true := by
  decide +kernel
def t122330 : CertTree := (.conflictDup 2 4 6 8)
theorem t122330_ok : checkTreeNode 12 85 12 [1,5,8,11,2,0,9,10,0,3,4] [] [] t122330 = true := by
  decide +kernel
def t122329 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122329_ok : checkTreeNode 12 85 12 [1,5,8,0,2,0,9,10,0,3,4] [11] [] t122329 = true := by
  decide +kernel
def t122328 : CertTree := (.conflictDup 0 3 8 10)
theorem t122328_ok : checkTreeNode 12 85 12 [1,5,8,0,2,10,9,0,11,3,4] [] [] t122328 = true := by
  decide +kernel
def t122327 : CertTree := (.advance 4 6 t160622)
theorem t122327_ok : checkTreeNode 12 85 12 [1,5,8,0,2,10,9,11,0,3,4] [] [] t122327 = true := by
  dsimp only [t122327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160622_ok]
  decide +kernel
def t122326 : CertTree := (.conflictDup 2 4 5 7)
theorem t122326_ok : checkTreeNode 12 85 12 [1,5,8,11,2,10,9,0,0,3,4] [] [] t122326 = true := by
  decide +kernel
def t122325 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t122325_ok : checkTreeNode 12 85 12 [1,5,8,0,2,10,9,0,0,3,4] [11] [] t122325 = true := by
  decide +kernel
def t122082 : CertTree := (.conflictDup 5 7 7 10)
theorem t122082_ok : checkTreeNode 12 85 12 [1,5,0,2,0,11,10,9,8,4,3] [] [] t122082 = true := by
  decide +kernel
def t122081 : CertTree := (.dual 10003 [(1429,p 0x3c631431882c418820c2),(4285,p 0x318c)] [])
theorem t122081_ok : checkTreeNode 12 85 12 [1,5,0,2,11,0,10,9,8,4,3] [] [] t122081 = true := by
  decide +kernel
def t122080 : CertTree := (.conflictDup 0 3 7 9)
theorem t122080_ok : checkTreeNode 12 85 12 [1,5,11,2,0,0,10,9,8,4,3] [] [] t122080 = true := by
  decide +kernel
def t122079 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t122079_ok : checkTreeNode 12 85 12 [1,5,0,2,0,0,10,9,8,4,3] [11] [] t122079 = true := by
  decide +kernel
def t122078 : CertTree := (.conflictDup 5 7 7 10)
theorem t122078_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,11,9,8,4,3] [] [] t122078 = true := by
  decide +kernel
def t122077 : CertTree := (.conflictDup 4 6 7 10)
theorem t122077_ok : checkTreeNode 12 85 12 [1,5,0,2,11,10,0,9,8,4,3] [] [] t122077 = true := by
  decide +kernel
def t122076 : CertTree := (.conflictDup 0 3 7 9)
theorem t122076_ok : checkTreeNode 12 85 12 [1,5,11,2,0,10,0,9,8,4,3] [] [] t122076 = true := by
  decide +kernel
def t122075 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122075_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,0,9,8,4,3] [11] [] t122075 = true := by
  decide +kernel
def t122074 : CertTree := (.advance 8 10 t160423)
theorem t122074_ok : checkTreeNode 12 85 12 [1,5,0,2,0,11,9,10,8,4,3] [] [] t122074 = true := by
  dsimp only [t122074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160423_ok]
  decide +kernel
def t122073 : CertTree := (.advance 8 10 t160422)
theorem t122073_ok : checkTreeNode 12 85 12 [1,5,0,2,11,0,9,10,8,4,3] [] [] t122073 = true := by
  dsimp only [t122073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160422_ok]
  decide +kernel
def t122072 : CertTree := (.conflictDup 1 4 7 9)
theorem t122072_ok : checkTreeNode 12 85 12 [1,5,11,2,0,0,9,10,8,4,3] [] [] t122072 = true := by
  decide +kernel
def t122071 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t122071_ok : checkTreeNode 12 85 12 [1,5,0,2,0,0,9,10,8,4,3] [11] [] t122071 = true := by
  decide +kernel
def t122070 : CertTree := (.conflictDup 5 7 7 9)
theorem t122070_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,9,11,8,4,3] [] [] t122070 = true := by
  decide +kernel
def t122069 : CertTree := (.advance 8 10 t160421)
theorem t122069_ok : checkTreeNode 12 85 12 [1,5,0,2,11,10,9,0,8,4,3] [] [] t122069 = true := by
  dsimp only [t122069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160421_ok]
  decide +kernel
def t122068 : CertTree := (.conflictDup 0 4 5 7)
theorem t122068_ok : checkTreeNode 12 85 12 [1,5,11,2,0,10,9,0,8,4,3] [] [] t122068 = true := by
  decide +kernel
def t122067 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t122067_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,9,0,8,4,3] [11] [] t122067 = true := by
  decide +kernel
def t122066 : CertTree := (.advance 8 10 t160420)
theorem t122066_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,11,10,8,4,3] [] [] t122066 = true := by
  dsimp only [t122066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160420_ok]
  decide +kernel
def t122065 : CertTree := (.conflictDup 3 6 7 10)
theorem t122065_ok : checkTreeNode 12 85 12 [1,5,0,2,11,9,0,10,8,4,3] [] [] t122065 = true := by
  decide +kernel
def t122064 : CertTree := (.conflictDup 1 4 7 9)
theorem t122064_ok : checkTreeNode 12 85 12 [1,5,11,2,0,9,0,10,8,4,3] [] [] t122064 = true := by
  decide +kernel
def t122063 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122063_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,0,10,8,4,3] [11] [] t122063 = true := by
  decide +kernel
def t122062 : CertTree := (.conflictDup 5 7 7 9)
theorem t122062_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,10,11,8,4,3] [] [] t122062 = true := by
  decide +kernel
def t122061 : CertTree := (.advance 8 10 t160419)
theorem t122061_ok : checkTreeNode 12 85 12 [1,5,0,2,11,9,10,0,8,4,3] [] [] t122061 = true := by
  dsimp only [t122061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160419_ok]
  decide +kernel
def t122060 : CertTree := (.conflictDup 0 4 5 7)
theorem t122060_ok : checkTreeNode 12 85 12 [1,5,11,2,0,9,10,0,8,4,3] [] [] t122060 = true := by
  decide +kernel
def t122059 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t122059_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,10,0,8,4,3] [11] [] t122059 = true := by
  decide +kernel
def t85379 : CertTree := (.branch false t122356 [(2,t122357),(3,t122358),(6,t122359),(8,t122360)])
theorem t85379_ok : checkTreeNode 12 85 11 [1,5,0,0,2,8,0,9,0,3,4] [] [] t85379 = true := by
  dsimp only [t85379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122356_ok,t122357_ok,t122358_ok,t122359_ok,t122360_ok]
  decide +kernel
def t85378 : CertTree := (.branch false t122351 [(2,t122352),(3,t122353),(7,t122354),(8,t122355)])
theorem t85378_ok : checkTreeNode 12 85 11 [1,5,0,0,2,8,9,0,0,3,4] [] [] t85378 = true := by
  dsimp only [t85378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122351_ok,t122352_ok,t122353_ok,t122354_ok,t122355_ok]
  decide +kernel
def t85377 : CertTree := (.branch false t122346 [(2,t122347),(5,t122348),(6,t122349),(8,t122350)])
theorem t85377_ok : checkTreeNode 12 85 11 [1,5,0,8,2,0,0,9,0,3,4] [] [] t85377 = true := by
  dsimp only [t85377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122346_ok,t122347_ok,t122348_ok,t122349_ok,t122350_ok]
  decide +kernel
def t85376 : CertTree := (.branch false t122341 [(2,t122342),(5,t122343),(7,t122344),(8,t122345)])
theorem t85376_ok : checkTreeNode 12 85 11 [1,5,0,8,2,0,9,0,0,3,4] [] [] t85376 = true := by
  dsimp only [t85376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122341_ok,t122342_ok,t122343_ok,t122344_ok,t122345_ok]
  decide +kernel
def t85375 : CertTree := (.conflictDup 1 3 8 10)
theorem t85375_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,0,9,10,3,4] [] [] t85375 = true := by
  decide +kernel
def t85374 : CertTree := (.branch false t122337 [(3,t122338),(5,t122339),(8,t122340)])
theorem t85374_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,10,9,0,3,4] [] [] t85374 = true := by
  dsimp only [t85374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122337_ok,t122338_ok,t122339_ok,t122340_ok]
  decide +kernel
def t85373 : CertTree := (.branch false t122333 [(3,t122334),(6,t122335),(8,t122336)])
theorem t85373_ok : checkTreeNode 12 85 11 [1,5,8,0,2,10,0,9,0,3,4] [] [] t85373 = true := by
  dsimp only [t85373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122333_ok,t122334_ok,t122335_ok,t122336_ok]
  decide +kernel
def t85372 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t85372_ok : checkTreeNode 12 85 11 [1,5,8,10,2,0,0,9,0,3,4] [] [] t85372 = true := by
  decide +kernel
def t85371 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85371_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,0,9,0,3,4] [10] [] t85371 = true := by
  decide +kernel
def t85370 : CertTree := (.conflictDup 1 3 8 10)
theorem t85370_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,9,0,10,3,4] [] [] t85370 = true := by
  decide +kernel
def t85369 : CertTree := (.branch false t122329 [(3,t122330),(5,t122331),(8,t122332)])
theorem t85369_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,9,10,0,3,4] [] [] t85369 = true := by
  dsimp only [t85369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122329_ok,t122330_ok,t122331_ok,t122332_ok]
  decide +kernel
def t85368 : CertTree := (.branch false t122325 [(3,t122326),(7,t122327),(8,t122328)])
theorem t85368_ok : checkTreeNode 12 85 11 [1,5,8,0,2,10,9,0,0,3,4] [] [] t85368 = true := by
  dsimp only [t85368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122325_ok,t122326_ok,t122327_ok,t122328_ok]
  decide +kernel
def t85367 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t85367_ok : checkTreeNode 12 85 11 [1,5,8,10,2,0,9,0,0,3,4] [] [] t85367 = true := by
  decide +kernel
def t85366 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85366_ok : checkTreeNode 12 85 11 [1,5,8,0,2,0,9,0,0,3,4] [10] [] t85366 = true := by
  decide +kernel
def t85076 : CertTree := (.branch false t122079 [(2,t122080),(4,t122081),(5,t122082)])
theorem t85076_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,10,9,8,4,3] [] [] t85076 = true := by
  dsimp only [t85076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122079_ok,t122080_ok,t122081_ok,t122082_ok]
  decide +kernel
def t85075 : CertTree := (.branch false t122075 [(2,t122076),(4,t122077),(6,t122078)])
theorem t85075_ok : checkTreeNode 12 85 11 [1,5,0,2,0,10,0,9,8,4,3] [] [] t85075 = true := by
  dsimp only [t85075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122075_ok,t122076_ok,t122077_ok,t122078_ok]
  decide +kernel
def t85074 : CertTree := (.conflictDup 3 5 8 10)
theorem t85074_ok : checkTreeNode 12 85 11 [1,5,0,2,10,0,0,9,8,4,3] [] [] t85074 = true := by
  decide +kernel
def t85073 : CertTree := (.conflictDup 1 3 8 11)
theorem t85073_ok : checkTreeNode 12 85 11 [1,5,10,2,0,0,0,9,8,4,3] [] [] t85073 = true := by
  decide +kernel
def t85072 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t85072_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,0,9,8,4,3] [10] [] t85072 = true := by
  decide +kernel
def t85071 : CertTree := (.branch false t122071 [(2,t122072),(4,t122073),(5,t122074)])
theorem t85071_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,9,10,8,4,3] [] [] t85071 = true := by
  dsimp only [t85071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122071_ok,t122072_ok,t122073_ok,t122074_ok]
  decide +kernel
def t85070 : CertTree := (.branch false t122067 [(2,t122068),(4,t122069),(7,t122070)])
theorem t85070_ok : checkTreeNode 12 85 11 [1,5,0,2,0,10,9,0,8,4,3] [] [] t85070 = true := by
  dsimp only [t85070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122067_ok,t122068_ok,t122069_ok,t122070_ok]
  decide +kernel
def t85069 : CertTree := (.conflictDup 3 5 8 10)
theorem t85069_ok : checkTreeNode 12 85 11 [1,5,0,2,10,0,9,0,8,4,3] [] [] t85069 = true := by
  decide +kernel
def t85068 : CertTree := (.conflictDup 1 3 8 11)
theorem t85068_ok : checkTreeNode 12 85 11 [1,5,10,2,0,0,9,0,8,4,3] [] [] t85068 = true := by
  decide +kernel
def t85067 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t85067_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,9,0,8,4,3] [10] [] t85067 = true := by
  decide +kernel
def t85066 : CertTree := (.branch false t122063 [(2,t122064),(4,t122065),(6,t122066)])
theorem t85066_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,0,10,8,4,3] [] [] t85066 = true := by
  dsimp only [t85066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122063_ok,t122064_ok,t122065_ok,t122066_ok]
  decide +kernel
def t85065 : CertTree := (.branch false t122059 [(2,t122060),(4,t122061),(7,t122062)])
theorem t85065_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,10,0,8,4,3] [] [] t85065 = true := by
  dsimp only [t85065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122059_ok,t122060_ok,t122061_ok,t122062_ok]
  decide +kernel
def t85064 : CertTree := (.conflictDup 3 5 8 10)
theorem t85064_ok : checkTreeNode 12 85 11 [1,5,0,2,10,9,0,0,8,4,3] [] [] t85064 = true := by
  decide +kernel
def t85063 : CertTree := (.conflictDup 1 3 8 11)
theorem t85063_ok : checkTreeNode 12 85 11 [1,5,10,2,0,9,0,0,8,4,3] [] [] t85063 = true := by
  decide +kernel
def t85062 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t85062_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,0,0,8,4,3] [10] [] t85062 = true := by
  decide +kernel
def t49440 : CertTree := (.dual 2 [(1,p 0x111ce71618c6),(1,p 0x44739c18c6)] [])
theorem t49440_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,0,0,9,3,4] [] [] t49440 = true := by
  decide +kernel
def t49439 : CertTree := (.advance 4 6 t85379)
theorem t49439_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,0,9,0,3,4] [] [] t49439 = true := by
  dsimp only [t49439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85379_ok]
  decide +kernel
def t49438 : CertTree := (.advance 4 6 t85378)
theorem t49438_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,9,0,0,3,4] [] [] t49438 = true := by
  dsimp only [t49438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85378_ok]
  decide +kernel
def t49437 : CertTree := (.dual 9999 [(714,p 0xbae88e730739439c834518828c2),(2857,p 0x1544739c18c6),(3572,p 0x2239ce)] [])
theorem t49437_ok : checkTreeNode 12 85 10 [1,5,0,9,2,8,0,0,0,3,4] [] [] t49437 = true := by
  decide +kernel
def t49436 : CertTree := (.dual 10000 [(3333,p 0x1544739c2908),(3334,p 0x1344739c2108),(3333,p 0x2239ce)] [])
theorem t49436_ok : checkTreeNode 12 85 10 [1,5,9,0,2,8,0,0,0,3,4] [] [] t49436 = true := by
  decide +kernel
def t49435 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t49435_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,0,0,0,3,4] [9] [] t49435 = true := by
  decide +kernel
def t49434 : CertTree := (.dual 2 [(1,p 0x44f34631418c6),(1,p 0x44739c18c6)] [])
theorem t49434_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,0,0,9,3,4] [] [] t49434 = true := by
  decide +kernel
def t49433 : CertTree := (.advance 3 5 t85377)
theorem t49433_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,0,9,0,3,4] [] [] t49433 = true := by
  dsimp only [t49433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85377_ok]
  decide +kernel
def t49432 : CertTree := (.advance 3 5 t85376)
theorem t49432_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,9,0,0,3,4] [] [] t49432 = true := by
  dsimp only [t49432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85376_ok]
  decide +kernel
def t49431 : CertTree := (.dual 9999 [(714,p 0xbae88e730739439c834518828c2),(2857,p 0x1544739c18c6),(3572,p 0x2239ce)] [])
theorem t49431_ok : checkTreeNode 12 85 10 [1,5,0,8,2,9,0,0,0,3,4] [] [] t49431 = true := by
  decide +kernel
def t49430 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t49430_ok : checkTreeNode 12 85 10 [1,5,9,8,2,0,0,0,0,3,4] [] [] t49430 = true := by
  decide +kernel
def t49429 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t49429_ok : checkTreeNode 12 85 10 [1,5,0,8,2,0,0,0,0,3,4] [9] [] t49429 = true := by
  decide +kernel
def t49428 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t49428_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,0,9,3,4] [] [] t49428 = true := by
  decide +kernel
def t49427 : CertTree := (.branch false t85371 [(3,t85372),(5,t85373),(6,t85374),(8,t85375)])
theorem t49427_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,9,0,3,4] [] [] t49427 = true := by
  dsimp only [t49427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85371_ok,t85372_ok,t85373_ok,t85374_ok,t85375_ok]
  decide +kernel
def t49426 : CertTree := (.branch false t85366 [(3,t85367),(5,t85368),(7,t85369),(8,t85370)])
theorem t49426_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,9,0,0,3,4] [] [] t49426 = true := by
  dsimp only [t49426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85366_ok,t85367_ok,t85368_ok,t85369_ok,t85370_ok]
  decide +kernel
def t49425 : CertTree := (.dual 10000 [(3333,p 0x1544739c2908),(3334,p 0x1344739c2108),(3333,p 0x2239ce)] [])
theorem t49425_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,0,0,0,3,4] [] [] t49425 = true := by
  decide +kernel
def t49424 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t49424_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,0,0,0,3,4] [] [] t49424 = true := by
  decide +kernel
def t49423 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t49423_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,0,0,3,4] [9] [] t49423 = true := by
  decide +kernel
def t49064 : CertTree := (.branch false t85072 [(2,t85073),(4,t85074),(5,t85075),(6,t85076)])
theorem t49064_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,0,9,8,4,3] [] [] t49064 = true := by
  dsimp only [t49064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85072_ok,t85073_ok,t85074_ok,t85075_ok,t85076_ok]
  decide +kernel
def t49063 : CertTree := (.branch false t85067 [(2,t85068),(4,t85069),(5,t85070),(7,t85071)])
theorem t49063_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,9,0,8,4,3] [] [] t49063 = true := by
  dsimp only [t49063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85067_ok,t85068_ok,t85069_ok,t85070_ok,t85071_ok]
  decide +kernel
def t49062 : CertTree := (.branch false t85062 [(2,t85063),(4,t85064),(6,t85065),(7,t85066)])
theorem t49062_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,0,0,8,4,3] [] [] t49062 = true := by
  dsimp only [t49062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85062_ok,t85063_ok,t85064_ok,t85065_ok,t85066_ok]
  decide +kernel
def t49061 : CertTree := (.dual 10003 [(1429,p 0x5513c631431882c418820c2),(4285,p 0x89e318c),(1429,p 0x39ce)] [])
theorem t49061_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,0,0,8,4,3] [] [] t49061 = true := by
  decide +kernel
def t49060 : CertTree := (.conflictDup 0 3 8 11)
theorem t49060_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,0,0,8,4,3] [] [] t49060 = true := by
  decide +kernel
def t49059 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t49059_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,0,0,8,4,3] [9] [] t49059 = true := by
  decide +kernel
def t25549 : CertTree := (.branch false t49435 [(2,t49436),(3,t49437),(6,t49438),(7,t49439),(8,t49440)])
theorem t25549_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,0,0,0,3,4] [] [] t25549 = true := by
  dsimp only [t25549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49435_ok,t49436_ok,t49437_ok,t49438_ok,t49439_ok,t49440_ok]
  decide +kernel
def t25548 : CertTree := (.branch false t49429 [(2,t49430),(5,t49431),(6,t49432),(7,t49433),(8,t49434)])
theorem t25548_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,0,0,0,3,4] [] [] t25548 = true := by
  dsimp only [t25548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49429_ok,t49430_ok,t49431_ok,t49432_ok,t49433_ok,t49434_ok]
  decide +kernel
def t25547 : CertTree := (.branch false t49423 [(3,t49424),(5,t49425),(6,t49426),(7,t49427),(8,t49428)])
theorem t25547_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,0,0,0,3,4] [] [] t25547 = true := by
  dsimp only [t25547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49423_ok,t49424_ok,t49425_ok,t49426_ok,t49427_ok,t49428_ok]
  decide +kernel
def t25546 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t25546_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,0,0,3,4] [8] [] t25546 = true := by
  decide +kernel
def t25227 : CertTree := (.branch false t49059 [(2,t49060),(4,t49061),(5,t49062),(6,t49063),(7,t49064)])
theorem t25227_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,0,8,4,3] [] [] t25227 = true := by
  dsimp only [t25227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49059_ok,t49060_ok,t49061_ok,t49062_ok,t49063_ok,t49064_ok]
  decide +kernel
end Pure12L85
