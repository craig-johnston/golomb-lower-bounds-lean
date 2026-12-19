import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209778 : CertTree := (.conflictDup 3 5 7 9)
theorem t209778_ok : checkTreeNode 12 85 16 [1,7,0,5,13,6,4,15,3,9,2] [] [] t209778 = true := by
  decide +kernel
def t209777 : CertTree := (.conflictDup 0 3 4 7)
theorem t209777_ok : checkTreeNode 12 85 16 [1,7,15,5,13,6,4,0,3,9,2] [] [] t209777 = true := by
  decide +kernel
def t209776 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209776_ok : checkTreeNode 12 85 16 [1,7,0,5,13,6,4,0,3,9,2] [15] [] t209776 = true := by
  decide +kernel
def t209775 : CertTree := (.conflictDup 2 4 7 9)
theorem t209775_ok : checkTreeNode 12 85 16 [1,7,13,5,0,6,4,15,3,9,2] [] [] t209775 = true := by
  decide +kernel
def t209774 : CertTree := (.conflictDup 1 4 4 7)
theorem t209774_ok : checkTreeNode 12 85 16 [1,7,13,5,15,6,4,0,3,9,2] [] [] t209774 = true := by
  decide +kernel
def t209773 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t209773_ok : checkTreeNode 12 85 16 [1,7,13,5,0,6,4,0,3,9,2] [15] [] t209773 = true := by
  decide +kernel
def t209772 : CertTree := (.conflictDup 3 6 7 10)
theorem t209772_ok : checkTreeNode 12 85 16 [1,6,0,5,9,12,4,15,3,8,2] [] [] t209772 = true := by
  decide +kernel
def t209771 : CertTree := (.conflictDup 1 3 4 6)
theorem t209771_ok : checkTreeNode 12 85 16 [1,6,15,5,9,12,4,0,3,8,2] [] [] t209771 = true := by
  decide +kernel
def t209770 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209770_ok : checkTreeNode 12 85 16 [1,6,0,5,9,12,4,0,3,8,2] [15] [] t209770 = true := by
  decide +kernel
def t209769 : CertTree := (.conflictDup 2 5 7 10)
theorem t209769_ok : checkTreeNode 12 85 16 [1,6,12,5,9,0,4,15,3,8,2] [] [] t209769 = true := by
  decide +kernel
def t209768 : CertTree := (.conflictDup 0 3 5 7)
theorem t209768_ok : checkTreeNode 12 85 16 [1,6,12,5,9,15,4,0,3,8,2] [] [] t209768 = true := by
  decide +kernel
def t209767 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t209767_ok : checkTreeNode 12 85 16 [1,6,12,5,9,0,4,0,3,8,2] [15] [] t209767 = true := by
  decide +kernel
def t206359 : CertTree := (.branch false t209776 [(2,t209777),(7,t209778)])
theorem t206359_ok : checkTreeNode 12 85 15 [1,7,0,5,13,6,4,0,3,9,2] [] [] t206359 = true := by
  dsimp only [t206359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209776_ok,t209777_ok,t209778_ok]
  decide +kernel
def t206358 : CertTree := (.branch false t209773 [(4,t209774),(7,t209775)])
theorem t206358_ok : checkTreeNode 12 85 15 [1,7,13,5,0,6,4,0,3,9,2] [] [] t206358 = true := by
  dsimp only [t206358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209773_ok,t209774_ok,t209775_ok]
  decide +kernel
def t206357 : CertTree := (.branch false t209770 [(2,t209771),(7,t209772)])
theorem t206357_ok : checkTreeNode 12 85 15 [1,6,0,5,9,12,4,0,3,8,2] [] [] t206357 = true := by
  dsimp only [t206357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209770_ok,t209771_ok,t209772_ok]
  decide +kernel
def t206356 : CertTree := (.branch false t209767 [(5,t209768),(7,t209769)])
theorem t206356_ok : checkTreeNode 12 85 15 [1,6,12,5,9,0,4,0,3,8,2] [] [] t206356 = true := by
  dsimp only [t206356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209767_ok,t209768_ok,t209769_ok]
  decide +kernel
def t196933 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t196933_ok : checkTreeNode 12 85 14 [1,7,0,5,0,6,4,13,3,9,2] [] [] t196933 = true := by
  decide +kernel
def t196932 : CertTree := (.advance 8 11 t206359)
theorem t196932_ok : checkTreeNode 12 85 14 [1,7,0,5,13,6,4,0,3,9,2] [] [] t196932 = true := by
  dsimp only [t196932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206359_ok]
  decide +kernel
def t196931 : CertTree := (.advance 8 11 t206358)
theorem t196931_ok : checkTreeNode 12 85 14 [1,7,13,5,0,6,4,0,3,9,2] [] [] t196931 = true := by
  dsimp only [t196931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206358_ok]
  decide +kernel
def t196930 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t196930_ok : checkTreeNode 12 85 14 [1,7,0,5,0,6,4,0,3,9,2] [13] [] t196930 = true := by
  decide +kernel
def t196929 : CertTree := (.advance 3 5 t206357)
theorem t196929_ok : checkTreeNode 12 85 14 [1,6,0,5,9,12,4,0,3,8,2] [] [] t196929 = true := by
  dsimp only [t196929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206357_ok]
  decide +kernel
def t196928 : CertTree := (.advance 3 5 t206356)
theorem t196928_ok : checkTreeNode 12 85 14 [1,6,12,5,9,0,4,0,3,8,2] [] [] t196928 = true := by
  dsimp only [t196928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206356_ok]
  decide +kernel
def t196927 : CertTree := (.conflictDup 2 5 7 10)
theorem t196927_ok : checkTreeNode 12 85 14 [1,0,5,10,7,12,4,13,3,6,2] [] [] t196927 = true := by
  decide +kernel
def t196926 : CertTree := (.conflictDup 0 3 4 6)
theorem t196926_ok : checkTreeNode 12 85 14 [1,13,5,10,7,12,4,0,3,6,2] [] [] t196926 = true := by
  decide +kernel
def t196925 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t196925_ok : checkTreeNode 12 85 14 [1,0,5,10,7,12,4,0,3,6,2] [13] [] t196925 = true := by
  decide +kernel
def t176959 : CertTree := (.branch false t196930 [(2,t196931),(4,t196932),(7,t196933)])
theorem t176959_ok : checkTreeNode 12 85 13 [1,7,0,5,0,6,4,0,3,9,2] [] [] t176959 = true := by
  dsimp only [t176959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196930_ok,t196931_ok,t196932_ok,t196933_ok]
  decide +kernel
def t176958 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t176958_ok : checkTreeNode 12 85 13 [1,6,0,5,9,0,4,12,3,8,2] [] [] t176958 = true := by
  decide +kernel
def t176957 : CertTree := (.advance 8 11 t196929)
theorem t176957_ok : checkTreeNode 12 85 13 [1,6,0,5,9,12,4,0,3,8,2] [] [] t176957 = true := by
  dsimp only [t176957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196929_ok]
  decide +kernel
def t176956 : CertTree := (.advance 8 11 t196928)
theorem t176956_ok : checkTreeNode 12 85 13 [1,6,12,5,9,0,4,0,3,8,2] [] [] t176956 = true := by
  dsimp only [t176956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196928_ok]
  decide +kernel
def t176955 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t176955_ok : checkTreeNode 12 85 13 [1,6,0,5,9,0,4,0,3,8,2] [12] [] t176955 = true := by
  decide +kernel
def t176954 : CertTree := (.conflictDup 4 7 7 10)
theorem t176954_ok : checkTreeNode 12 85 13 [1,0,5,0,7,10,4,12,3,6,2] [] [] t176954 = true := by
  decide +kernel
def t176953 : CertTree := (.conflictDup 2 4 4 6)
theorem t176953_ok : checkTreeNode 12 85 13 [1,0,5,12,7,10,4,0,3,6,2] [] [] t176953 = true := by
  decide +kernel
def t176952 : CertTree := (.conflictDup 1 3 4 6)
theorem t176952_ok : checkTreeNode 12 85 13 [1,12,5,0,7,10,4,0,3,6,2] [] [] t176952 = true := by
  decide +kernel
def t176951 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176951_ok : checkTreeNode 12 85 13 [1,0,5,0,7,10,4,0,3,6,2] [12] [] t176951 = true := by
  decide +kernel
def t176950 : CertTree := (.conflictDup 2 4 7 9)
theorem t176950_ok : checkTreeNode 12 85 13 [1,0,5,10,7,0,4,12,3,6,2] [] [] t176950 = true := by
  decide +kernel
def t176949 : CertTree := (.branch false t196925 [(1,t196926),(7,t196927)])
theorem t176949_ok : checkTreeNode 12 85 13 [1,0,5,10,7,12,4,0,3,6,2] [] [] t176949 = true := by
  dsimp only [t176949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196925_ok,t196926_ok,t196927_ok]
  decide +kernel
def t176948 : CertTree := (.conflictDup 1 3 3 5)
theorem t176948_ok : checkTreeNode 12 85 13 [1,12,5,10,7,0,4,0,3,6,2] [] [] t176948 = true := by
  decide +kernel
def t176947 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t176947_ok : checkTreeNode 12 85 13 [1,0,5,10,7,0,4,0,3,6,2] [12] [] t176947 = true := by
  decide +kernel
def t143797 : CertTree := (.advance 8 10 t176959)
theorem t143797_ok : checkTreeNode 12 85 12 [1,7,0,5,0,6,4,0,3,9,2] [] [] t143797 = true := by
  dsimp only [t143797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176959_ok]
  decide +kernel
def t143796 : CertTree := (.conflictDup 1 3 8 11)
theorem t143796_ok : checkTreeNode 12 85 12 [1,7,9,5,0,6,4,0,3,11,2] [] [] t143796 = true := by
  decide +kernel
def t143795 : CertTree := (.conflictDup 2 4 7 9)
theorem t143795_ok : checkTreeNode 12 85 12 [1,7,9,5,0,6,4,11,3,0,2] [] [] t143795 = true := by
  decide +kernel
def t143794 : CertTree := (.conflictDup 1 4 4 7)
theorem t143794_ok : checkTreeNode 12 85 12 [1,7,9,5,11,6,4,0,3,0,2] [] [] t143794 = true := by
  decide +kernel
def t143793 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t143793_ok : checkTreeNode 12 85 12 [1,7,9,5,0,6,4,0,3,0,2] [11] [] t143793 = true := by
  decide +kernel
def t143792 : CertTree := (.branch false t176955 [(2,t176956),(5,t176957),(7,t176958)])
theorem t143792_ok : checkTreeNode 12 85 12 [1,6,0,5,9,0,4,0,3,8,2] [] [] t143792 = true := by
  dsimp only [t143792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176955_ok,t176956_ok,t176957_ok,t176958_ok]
  decide +kernel
def t143791 : CertTree := (.branch false t176951 [(1,t176952),(3,t176953),(7,t176954)])
theorem t143791_ok : checkTreeNode 12 85 12 [1,0,5,0,7,10,4,0,3,6,2] [] [] t143791 = true := by
  dsimp only [t143791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176951_ok,t176952_ok,t176953_ok,t176954_ok]
  decide +kernel
def t143790 : CertTree := (.branch false t176947 [(1,t176948),(5,t176949),(7,t176950)])
theorem t143790_ok : checkTreeNode 12 85 12 [1,0,5,10,7,0,4,0,3,6,2] [] [] t143790 = true := by
  dsimp only [t143790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176947_ok,t176948_ok,t176949_ok,t176950_ok]
  decide +kernel
def t143789 : CertTree := (.conflictDup 0 3 9 11)
theorem t143789_ok : checkTreeNode 12 85 12 [1,7,5,0,9,6,4,0,3,11,2] [] [] t143789 = true := by
  decide +kernel
def t143788 : CertTree := (.conflictDup 4 6 6 8)
theorem t143788_ok : checkTreeNode 12 85 12 [1,7,5,0,9,6,4,11,3,0,2] [] [] t143788 = true := by
  decide +kernel
def t143787 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t143787_ok : checkTreeNode 12 85 12 [1,7,5,11,9,6,4,0,3,0,2] [] [] t143787 = true := by
  decide +kernel
def t143786 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t143786_ok : checkTreeNode 12 85 12 [1,7,5,0,9,6,4,0,3,0,2] [11] [] t143786 = true := by
  decide +kernel
def t104800 : CertTree := (.advance 9 11 t143797)
theorem t104800_ok : checkTreeNode 12 85 11 [1,7,0,5,0,6,4,0,3,9,2] [] [] t104800 = true := by
  dsimp only [t104800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143797_ok]
  decide +kernel
def t104799 : CertTree := (.branch false t143793 [(4,t143794),(7,t143795),(9,t143796)])
theorem t104799_ok : checkTreeNode 12 85 11 [1,7,9,5,0,6,4,0,3,0,2] [] [] t104799 = true := by
  dsimp only [t104799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143793_ok,t143794_ok,t143795_ok,t143796_ok]
  decide +kernel
def t104798 : CertTree := (.conflictDup 4 6 8 11)
theorem t104798_ok : checkTreeNode 12 85 11 [1,7,0,5,6,9,4,0,3,10,2] [] [] t104798 = true := by
  decide +kernel
def t104797 : CertTree := (.conflictDup 5 7 7 9)
theorem t104797_ok : checkTreeNode 12 85 11 [1,7,0,5,6,9,4,10,3,0,2] [] [] t104797 = true := by
  decide +kernel
def t104796 : CertTree := (.conflictDup 2 4 4 6)
theorem t104796_ok : checkTreeNode 12 85 11 [1,7,10,5,6,9,4,0,3,0,2] [] [] t104796 = true := by
  decide +kernel
def t104795 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104795_ok : checkTreeNode 12 85 11 [1,7,0,5,6,9,4,0,3,0,2] [10] [] t104795 = true := by
  decide +kernel
def t104794 : CertTree := (.advance 8 10 t143792)
theorem t104794_ok : checkTreeNode 12 85 11 [1,6,0,5,9,0,4,0,3,8,2] [] [] t104794 = true := by
  dsimp only [t104794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143792_ok]
  decide +kernel
def t104793 : CertTree := (.conflictDup 5 7 9 11)
theorem t104793_ok : checkTreeNode 12 85 11 [1,6,0,5,9,8,4,0,3,10,2] [] [] t104793 = true := by
  decide +kernel
def t104792 : CertTree := (.conflictDup 4 6 6 9)
theorem t104792_ok : checkTreeNode 12 85 11 [1,6,0,5,9,8,4,10,3,0,2] [] [] t104792 = true := by
  decide +kernel
def t104791 : CertTree := (.conflictDup 1 4 4 7)
theorem t104791_ok : checkTreeNode 12 85 11 [1,6,10,5,9,8,4,0,3,0,2] [] [] t104791 = true := by
  decide +kernel
def t104790 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104790_ok : checkTreeNode 12 85 11 [1,6,0,5,9,8,4,0,3,0,2] [10] [] t104790 = true := by
  decide +kernel
def t104789 : CertTree := (.conflictDup 6 8 8 11)
theorem t104789_ok : checkTreeNode 12 85 11 [1,6,0,5,8,0,4,10,3,9,2] [] [] t104789 = true := by
  decide +kernel
def t104788 : CertTree := (.conflictDup 5 7 8 11)
theorem t104788_ok : checkTreeNode 12 85 11 [1,6,0,5,8,10,4,0,3,9,2] [] [] t104788 = true := by
  decide +kernel
def t104787 : CertTree := (.dual 16 [(1,p 0x5cb41c98e62873103986),(1,p 0x2e4a0e3c73143188),(1,p 0x318c)] [])
theorem t104787_ok : checkTreeNode 12 85 11 [1,6,10,5,8,0,4,0,3,9,2] [] [] t104787 = true := by
  decide +kernel
def t104786 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t104786_ok : checkTreeNode 12 85 11 [1,6,0,5,8,0,4,0,3,9,2] [10] [] t104786 = true := by
  decide +kernel
def t104785 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t104785_ok : checkTreeNode 12 85 11 [1,0,5,0,7,0,4,10,3,6,2] [] [] t104785 = true := by
  decide +kernel
def t104784 : CertTree := (.advance 8 11 t143791)
theorem t104784_ok : checkTreeNode 12 85 11 [1,0,5,0,7,10,4,0,3,6,2] [] [] t104784 = true := by
  dsimp only [t104784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143791_ok]
  decide +kernel
def t104783 : CertTree := (.advance 8 11 t143790)
theorem t104783_ok : checkTreeNode 12 85 11 [1,0,5,10,7,0,4,0,3,6,2] [] [] t104783 = true := by
  dsimp only [t104783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143790_ok]
  decide +kernel
def t104782 : CertTree := (.conflictDup 0 2 8 11)
theorem t104782_ok : checkTreeNode 12 85 11 [1,10,5,0,7,0,4,0,3,6,2] [] [] t104782 = true := by
  decide +kernel
def t104781 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t104781_ok : checkTreeNode 12 85 11 [1,0,5,0,7,0,4,0,3,6,2] [10] [] t104781 = true := by
  decide +kernel
def t104780 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t104780_ok : checkTreeNode 12 85 11 [1,0,5,7,0,0,4,10,3,6,2] [] [] t104780 = true := by
  decide +kernel
def t104779 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e394818a3122082),(2,p 0x14a50a1082)] [])
theorem t104779_ok : checkTreeNode 12 85 11 [1,0,5,7,0,10,4,0,3,6,2] [] [] t104779 = true := by
  decide +kernel
def t104778 : CertTree := (.dual 16 [(1,p 0x2e5a0e4c731439881cc3162882),(1,p 0x1725071e398a18c4122082),(1,p 0x18c60a1082)] [])
theorem t104778_ok : checkTreeNode 12 85 11 [1,0,5,7,10,0,4,0,3,6,2] [] [] t104778 = true := by
  decide +kernel
def t104777 : CertTree := (.conflictDup 0 2 8 11)
theorem t104777_ok : checkTreeNode 12 85 11 [1,10,5,7,0,0,4,0,3,6,2] [] [] t104777 = true := by
  decide +kernel
def t104776 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t104776_ok : checkTreeNode 12 85 11 [1,0,5,7,0,0,4,0,3,6,2] [10] [] t104776 = true := by
  decide +kernel
def t104775 : CertTree := (.branch false t143786 [(3,t143787),(7,t143788),(9,t143789)])
theorem t104775_ok : checkTreeNode 12 85 11 [1,7,5,0,9,6,4,0,3,0,2] [] [] t104775 = true := by
  dsimp only [t104775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143786_ok,t143787_ok,t143788_ok,t143789_ok]
  decide +kernel
def t104774 : CertTree := (.conflictDup 0 3 9 11)
theorem t104774_ok : checkTreeNode 12 85 11 [1,6,5,0,8,9,4,0,3,10,2] [] [] t104774 = true := by
  decide +kernel
def t104773 : CertTree := (.conflictDup 5 7 7 9)
theorem t104773_ok : checkTreeNode 12 85 11 [1,6,5,0,8,9,4,10,3,0,2] [] [] t104773 = true := by
  decide +kernel
def t104772 : CertTree := (.conflictDup 1 4 4 7)
theorem t104772_ok : checkTreeNode 12 85 11 [1,6,5,10,8,9,4,0,3,0,2] [] [] t104772 = true := by
  decide +kernel
def t104771 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104771_ok : checkTreeNode 12 85 11 [1,6,5,0,8,9,4,0,3,0,2] [10] [] t104771 = true := by
  decide +kernel
def t66988 : CertTree := (.advance 5 7 t104800)
theorem t66988_ok : checkTreeNode 12 85 10 [1,7,0,5,0,6,4,0,3,9,2] [] [] t66988 = true := by
  dsimp only [t66988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104800_ok]
  decide +kernel
def t66987 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t66987_ok : checkTreeNode 12 85 10 [1,7,0,5,0,6,4,9,3,0,2] [] [] t66987 = true := by
  decide +kernel
def t66986 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x172d49264a0e2c418820c2),(3462,p 0x5294)] [])
theorem t66986_ok : checkTreeNode 12 85 10 [1,7,0,5,9,6,4,0,3,0,2] [] [] t66986 = true := by
  decide +kernel
def t66985 : CertTree := (.advance 5 7 t104799)
theorem t66985_ok : checkTreeNode 12 85 10 [1,7,9,5,0,6,4,0,3,0,2] [] [] t66985 = true := by
  dsimp only [t66985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104799_ok]
  decide +kernel
def t66984 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66984_ok : checkTreeNode 12 85 10 [1,7,0,5,0,6,4,0,3,0,2] [9] [] t66984 = true := by
  decide +kernel
def t66983 : CertTree := (.conflictDup 3 5 9 11)
theorem t66983_ok : checkTreeNode 12 85 10 [1,7,0,5,6,0,4,0,3,9,2] [] [] t66983 = true := by
  decide +kernel
def t66982 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t66982_ok : checkTreeNode 12 85 10 [1,7,0,5,6,0,4,9,3,0,2] [] [] t66982 = true := by
  decide +kernel
def t66981 : CertTree := (.branch false t104795 [(2,t104796),(7,t104797),(9,t104798)])
theorem t66981_ok : checkTreeNode 12 85 10 [1,7,0,5,6,9,4,0,3,0,2] [] [] t66981 = true := by
  dsimp only [t66981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104795_ok,t104796_ok,t104797_ok,t104798_ok]
  decide +kernel
def t66980 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66980_ok : checkTreeNode 12 85 10 [1,7,9,5,6,0,4,0,3,0,2] [] [] t66980 = true := by
  decide +kernel
def t66979 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66979_ok : checkTreeNode 12 85 10 [1,7,0,5,6,0,4,0,3,0,2] [9] [] t66979 = true := by
  decide +kernel
def t66978 : CertTree := (.conflictDup 6 8 8 11)
theorem t66978_ok : checkTreeNode 12 85 10 [1,6,0,5,0,0,4,9,3,8,2] [] [] t66978 = true := by
  decide +kernel
def t66977 : CertTree := (.conflictDup 5 7 8 11)
theorem t66977_ok : checkTreeNode 12 85 10 [1,6,0,5,0,9,4,0,3,8,2] [] [] t66977 = true := by
  decide +kernel
def t66976 : CertTree := (.advance 9 11 t104794)
theorem t66976_ok : checkTreeNode 12 85 10 [1,6,0,5,9,0,4,0,3,8,2] [] [] t66976 = true := by
  dsimp only [t66976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104794_ok]
  decide +kernel
def t66975 : CertTree := (.dual 4 [(2,p 0x44841c7962948)] [])
theorem t66975_ok : checkTreeNode 12 85 10 [1,6,9,5,0,0,4,0,3,8,2] [] [] t66975 = true := by
  decide +kernel
def t66974 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t66974_ok : checkTreeNode 12 85 10 [1,6,0,5,0,0,4,0,3,8,2] [9] [] t66974 = true := by
  decide +kernel
def t66973 : CertTree := (.conflictDup 5 7 8 10)
theorem t66973_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,4,0,3,9,2] [] [] t66973 = true := by
  decide +kernel
def t66972 : CertTree := (.conflictDup 5 7 7 9)
theorem t66972_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,4,9,3,0,2] [] [] t66972 = true := by
  decide +kernel
def t66971 : CertTree := (.branch false t104790 [(2,t104791),(7,t104792),(9,t104793)])
theorem t66971_ok : checkTreeNode 12 85 10 [1,6,0,5,9,8,4,0,3,0,2] [] [] t66971 = true := by
  dsimp only [t66971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104790_ok,t104791_ok,t104792_ok,t104793_ok]
  decide +kernel
def t66970 : CertTree := (.dual 10001 [(625,p 0x2e5a924c941c420c3c72902946),(1563,p 0xb96a49325071a2948),(312,p 0xb96a49121071a2948)] [])
theorem t66970_ok : checkTreeNode 12 85 10 [1,6,9,5,0,8,4,0,3,0,2] [] [] t66970 = true := by
  decide +kernel
def t66969 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66969_ok : checkTreeNode 12 85 10 [1,6,0,5,0,8,4,0,3,0,2] [9] [] t66969 = true := by
  decide +kernel
def t66968 : CertTree := (.branch false t104786 [(2,t104787),(5,t104788),(7,t104789)])
theorem t66968_ok : checkTreeNode 12 85 10 [1,6,0,5,8,0,4,0,3,9,2] [] [] t66968 = true := by
  dsimp only [t66968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104786_ok,t104787_ok,t104788_ok,t104789_ok]
  decide +kernel
def t66967 : CertTree := (.conflictDup 3 5 6 8)
theorem t66967_ok : checkTreeNode 12 85 10 [1,6,0,5,8,0,4,9,3,0,2] [] [] t66967 = true := by
  decide +kernel
def t66966 : CertTree := (.conflictDup 3 5 5 7)
theorem t66966_ok : checkTreeNode 12 85 10 [1,6,0,5,8,9,4,0,3,0,2] [] [] t66966 = true := by
  decide +kernel
def t66965 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66965_ok : checkTreeNode 12 85 10 [1,6,9,5,8,0,4,0,3,0,2] [] [] t66965 = true := by
  decide +kernel
def t66964 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t66964_ok : checkTreeNode 12 85 10 [1,6,0,5,8,0,4,0,3,0,2] [9] [] t66964 = true := by
  decide +kernel
def t66963 : CertTree := (.branch false t104781 [(1,t104782),(3,t104783),(5,t104784),(7,t104785)])
theorem t66963_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,4,0,3,6,2] [] [] t66963 = true := by
  dsimp only [t66963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104781_ok,t104782_ok,t104783_ok,t104784_ok,t104785_ok]
  decide +kernel
def t66962 : CertTree := (.branch false t104776 [(1,t104777),(4,t104778),(5,t104779),(7,t104780)])
theorem t66962_ok : checkTreeNode 12 85 10 [1,0,5,7,0,0,4,0,3,6,2] [] [] t66962 = true := by
  dsimp only [t66962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104776_ok,t104777_ok,t104778_ok,t104779_ok,t104780_ok]
  decide +kernel
def t66961 : CertTree := (.conflictDup 1 3 8 10)
theorem t66961_ok : checkTreeNode 12 85 10 [1,7,5,0,0,6,4,0,3,9,2] [] [] t66961 = true := by
  decide +kernel
def t66960 : CertTree := (.conflictDup 1 3 7 9)
theorem t66960_ok : checkTreeNode 12 85 10 [1,7,5,0,0,6,4,9,3,0,2] [] [] t66960 = true := by
  decide +kernel
def t66959 : CertTree := (.advance 5 7 t104775)
theorem t66959_ok : checkTreeNode 12 85 10 [1,7,5,0,9,6,4,0,3,0,2] [] [] t66959 = true := by
  dsimp only [t66959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104775_ok]
  decide +kernel
def t66958 : CertTree := (.dual 10001 [(625,p 0x2e5a924c941c420c3c72902946),(1563,p 0xb96a49325071a2948),(312,p 0xb96a49121071a2948)] [])
theorem t66958_ok : checkTreeNode 12 85 10 [1,7,5,9,0,6,4,0,3,0,2] [] [] t66958 = true := by
  decide +kernel
def t66957 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t66957_ok : checkTreeNode 12 85 10 [1,7,5,0,0,6,4,0,3,0,2] [9] [] t66957 = true := by
  decide +kernel
def t66956 : CertTree := (.conflictDup 1 3 8 10)
theorem t66956_ok : checkTreeNode 12 85 10 [1,7,5,0,6,0,4,0,3,9,2] [] [] t66956 = true := by
  decide +kernel
def t66955 : CertTree := (.conflictDup 1 3 7 9)
theorem t66955_ok : checkTreeNode 12 85 10 [1,7,5,0,6,0,4,9,3,0,2] [] [] t66955 = true := by
  decide +kernel
def t66954 : CertTree := (.conflictDup 0 3 5 7)
theorem t66954_ok : checkTreeNode 12 85 10 [1,7,5,0,6,9,4,0,3,0,2] [] [] t66954 = true := by
  decide +kernel
def t66953 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66953_ok : checkTreeNode 12 85 10 [1,7,5,9,6,0,4,0,3,0,2] [] [] t66953 = true := by
  decide +kernel
def t66952 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66952_ok : checkTreeNode 12 85 10 [1,7,5,0,6,0,4,0,3,0,2] [9] [] t66952 = true := by
  decide +kernel
def t66951 : CertTree := (.conflictDup 1 3 9 11)
theorem t66951_ok : checkTreeNode 12 85 10 [1,6,5,0,8,0,4,0,3,9,2] [] [] t66951 = true := by
  decide +kernel
def t66950 : CertTree := (.conflictDup 0 3 7 9)
theorem t66950_ok : checkTreeNode 12 85 10 [1,6,5,0,8,0,4,9,3,0,2] [] [] t66950 = true := by
  decide +kernel
def t66949 : CertTree := (.branch false t104771 [(3,t104772),(7,t104773),(9,t104774)])
theorem t66949_ok : checkTreeNode 12 85 10 [1,6,5,0,8,9,4,0,3,0,2] [] [] t66949 = true := by
  dsimp only [t66949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104771_ok,t104772_ok,t104773_ok,t104774_ok]
  decide +kernel
def t66948 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t66948_ok : checkTreeNode 12 85 10 [1,6,5,9,8,0,4,0,3,0,2] [] [] t66948 = true := by
  decide +kernel
def t66947 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t66947_ok : checkTreeNode 12 85 10 [1,6,5,0,8,0,4,0,3,0,2] [9] [] t66947 = true := by
  decide +kernel
def t36056 : CertTree := (.conflictDup 5 7 9 11)
theorem t36056_ok : checkTreeNode 12 85 9 [1,0,7,5,0,6,4,0,3,8,2] [] [] t36056 = true := by
  decide +kernel
def t36055 : CertTree := (.conflictDup 2 4 6 8)
theorem t36055_ok : checkTreeNode 12 85 9 [1,0,7,5,0,6,4,8,3,0,2] [] [] t36055 = true := by
  decide +kernel
def t36054 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t36054_ok : checkTreeNode 12 85 9 [1,0,7,5,8,6,4,0,3,0,2] [] [] t36054 = true := by
  decide +kernel
def t36053 : CertTree := (.dual 16 [(1,p 0x2e5a924c941c4a0c3c72902946),(2,p 0xb96a49325071a2948),(1,p 0xb96a49121071a2948)] [])
theorem t36053_ok : checkTreeNode 12 85 9 [1,8,7,5,0,6,4,0,3,0,2] [] [] t36053 = true := by
  decide +kernel
def t36052 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t36052_ok : checkTreeNode 12 85 9 [1,0,7,5,0,6,4,0,3,0,2] [8] [] t36052 = true := by
  decide +kernel
def t36051 : CertTree := (.branch false t66984 [(2,t66985),(4,t66986),(7,t66987),(9,t66988)])
theorem t36051_ok : checkTreeNode 12 85 9 [1,7,0,5,0,6,4,0,3,0,2] [] [] t36051 = true := by
  dsimp only [t36051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66984_ok,t66985_ok,t66986_ok,t66987_ok,t66988_ok]
  decide +kernel
def t36050 : CertTree := (.conflictDup 6 8 8 11)
theorem t36050_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,4,8,3,7,2] [] [] t36050 = true := by
  decide +kernel
def t36049 : CertTree := (.conflictDup 5 7 8 11)
theorem t36049_ok : checkTreeNode 12 85 9 [1,0,0,5,6,8,4,0,3,7,2] [] [] t36049 = true := by
  decide +kernel
def t36048 : CertTree := (.dual 9999 [(333,p 0x2e5a0e44831439881cc3162882),(334,p 0x2e5a0e44731439881cc3162882),(333,p 0x2e5a0e447314398818c3162882),(333,p 0x890838f18c5122082)] [])
theorem t36048_ok : checkTreeNode 12 85 9 [1,0,8,5,6,0,4,0,3,7,2] [] [] t36048 = true := by
  decide +kernel
def t36047 : CertTree := (.conflictDup 0 2 9 11)
theorem t36047_ok : checkTreeNode 12 85 9 [1,8,0,5,6,0,4,0,3,7,2] [] [] t36047 = true := by
  decide +kernel
def t36046 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t36046_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,4,0,3,7,2] [8] [] t36046 = true := by
  decide +kernel
def t36045 : CertTree := (.branch false t66979 [(2,t66980),(5,t66981),(7,t66982),(9,t66983)])
theorem t36045_ok : checkTreeNode 12 85 9 [1,7,0,5,6,0,4,0,3,0,2] [] [] t36045 = true := by
  dsimp only [t36045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66979_ok,t66980_ok,t66981_ok,t66982_ok,t66983_ok]
  decide +kernel
def t36044 : CertTree := (.conflictDup 6 8 8 11)
theorem t36044_ok : checkTreeNode 12 85 9 [1,0,6,5,0,0,4,8,3,7,2] [] [] t36044 = true := by
  decide +kernel
def t36043 : CertTree := (.conflictDup 5 7 8 11)
theorem t36043_ok : checkTreeNode 12 85 9 [1,0,6,5,0,8,4,0,3,7,2] [] [] t36043 = true := by
  decide +kernel
def t36042 : CertTree := (.dual 9999 [(333,p 0x2e5a0e44831439881cc3162882),(334,p 0x2e5a0e44731439881cc3162882),(333,p 0x2e5a0e447314398818c3162882),(333,p 0x890838f18c5122082)] [])
theorem t36042_ok : checkTreeNode 12 85 9 [1,0,6,5,8,0,4,0,3,7,2] [] [] t36042 = true := by
  decide +kernel
def t36041 : CertTree := (.conflictDup 0 2 9 11)
theorem t36041_ok : checkTreeNode 12 85 9 [1,8,6,5,0,0,4,0,3,7,2] [] [] t36041 = true := by
  decide +kernel
def t36040 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t36040_ok : checkTreeNode 12 85 9 [1,0,6,5,0,0,4,0,3,7,2] [8] [] t36040 = true := by
  decide +kernel
def t36039 : CertTree := (.branch false t66974 [(2,t66975),(4,t66976),(5,t66977),(7,t66978)])
theorem t36039_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,4,0,3,8,2] [] [] t36039 = true := by
  dsimp only [t36039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66974_ok,t66975_ok,t66976_ok,t66977_ok,t66978_ok]
  decide +kernel
def t36038 : CertTree := (.dual 10001 [(88,p 0x172d4916a40b51cba6414834518828c2),(131,p 0x172d4916a40b51c9a6394834518828c2),(307,p 0x172d4916a40b51c9a2394834518828c2),(88,p 0x172d4916a40b51c9a239482c418820c2),(132,p 0x172d4916a40b51c9a231482c418820c2),(350,p 0x172d4916a40b51c89e29482c418820c2),(132,p 0x172d4916a40b51c89e294824318818c2)] [])
theorem t36038_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,4,8,3,0,2] [] [] t36038 = true := by
  decide +kernel
def t36037 : CertTree := (.branch false t66969 [(2,t66970),(4,t66971),(7,t66972),(9,t66973)])
theorem t36037_ok : checkTreeNode 12 85 9 [1,6,0,5,0,8,4,0,3,0,2] [] [] t36037 = true := by
  dsimp only [t36037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66969_ok,t66970_ok,t66971_ok,t66972_ok,t66973_ok]
  decide +kernel
def t36036 : CertTree := (.branch false t66964 [(2,t66965),(5,t66966),(7,t66967),(9,t66968)])
theorem t36036_ok : checkTreeNode 12 85 9 [1,6,0,5,8,0,4,0,3,0,2] [] [] t36036 = true := by
  dsimp only [t36036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66964_ok,t66965_ok,t66966_ok,t66967_ok,t66968_ok]
  decide +kernel
def t36035 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t36035_ok : checkTreeNode 12 85 9 [1,6,8,5,0,0,4,0,3,0,2] [] [] t36035 = true := by
  decide +kernel
def t36034 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t36034_ok : checkTreeNode 12 85 9 [1,6,0,5,0,0,4,0,3,0,2] [8] [] t36034 = true := by
  decide +kernel
def t36033 : CertTree := (.advance 8 10 t66963)
theorem t36033_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,4,0,3,6,2] [] [] t36033 = true := by
  dsimp only [t36033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66963_ok]
  decide +kernel
def t36032 : CertTree := (.advance 8 10 t66962)
theorem t36032_ok : checkTreeNode 12 85 9 [1,0,5,7,0,0,4,0,3,6,2] [] [] t36032 = true := by
  dsimp only [t36032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66962_ok]
  decide +kernel
def t36031 : CertTree := (.conflictDup 5 7 9 11)
theorem t36031_ok : checkTreeNode 12 85 9 [1,0,5,7,0,6,4,0,3,8,2] [] [] t36031 = true := by
  decide +kernel
def t36030 : CertTree := (.conflictDup 2 4 6 8)
theorem t36030_ok : checkTreeNode 12 85 9 [1,0,5,7,0,6,4,8,3,0,2] [] [] t36030 = true := by
  decide +kernel
def t36029 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t36029_ok : checkTreeNode 12 85 9 [1,0,5,7,8,6,4,0,3,0,2] [] [] t36029 = true := by
  decide +kernel
def t36028 : CertTree := (.dual 40 [(2,p 0xb96a493250710830f18a40a51852882942),(7,p 0xb96a49325071a2948),(1,p 0xb96a49121071a2948)] [])
theorem t36028_ok : checkTreeNode 12 85 9 [1,8,5,7,0,6,4,0,3,0,2] [] [] t36028 = true := by
  decide +kernel
def t36027 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t36027_ok : checkTreeNode 12 85 9 [1,0,5,7,0,6,4,0,3,0,2] [8] [] t36027 = true := by
  decide +kernel
def t36026 : CertTree := (.branch false t66957 [(3,t66958),(4,t66959),(7,t66960),(9,t66961)])
theorem t36026_ok : checkTreeNode 12 85 9 [1,7,5,0,0,6,4,0,3,0,2] [] [] t36026 = true := by
  dsimp only [t36026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66957_ok,t66958_ok,t66959_ok,t66960_ok,t66961_ok]
  decide +kernel
def t36025 : CertTree := (.conflictDup 6 8 8 11)
theorem t36025_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,4,8,3,7,2] [] [] t36025 = true := by
  decide +kernel
def t36024 : CertTree := (.conflictDup 5 7 8 11)
theorem t36024_ok : checkTreeNode 12 85 9 [1,0,5,0,6,8,4,0,3,7,2] [] [] t36024 = true := by
  decide +kernel
def t36023 : CertTree := (.dual 9999 [(333,p 0x2e5a0e44831439881cc3162882),(334,p 0x2e5a0e44731439881cc3162882),(333,p 0x2e5a0e447314398818c3162882),(333,p 0x890838f18c5122082)] [])
theorem t36023_ok : checkTreeNode 12 85 9 [1,0,5,8,6,0,4,0,3,7,2] [] [] t36023 = true := by
  decide +kernel
def t36022 : CertTree := (.conflictDup 0 2 9 11)
theorem t36022_ok : checkTreeNode 12 85 9 [1,8,5,0,6,0,4,0,3,7,2] [] [] t36022 = true := by
  decide +kernel
def t36021 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t36021_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,4,0,3,7,2] [8] [] t36021 = true := by
  decide +kernel
def t36020 : CertTree := (.branch false t66952 [(3,t66953),(5,t66954),(7,t66955),(9,t66956)])
theorem t36020_ok : checkTreeNode 12 85 9 [1,7,5,0,6,0,4,0,3,0,2] [] [] t36020 = true := by
  dsimp only [t36020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66952_ok,t66953_ok,t66954_ok,t66955_ok,t66956_ok]
  decide +kernel
def t36019 : CertTree := (.conflictDup 6 8 8 11)
theorem t36019_ok : checkTreeNode 12 85 9 [1,0,5,6,0,0,4,8,3,7,2] [] [] t36019 = true := by
  decide +kernel
def t36018 : CertTree := (.conflictDup 5 7 8 11)
theorem t36018_ok : checkTreeNode 12 85 9 [1,0,5,6,0,8,4,0,3,7,2] [] [] t36018 = true := by
  decide +kernel
def t36017 : CertTree := (.dual 9999 [(333,p 0x2e5a0e44831439881cc3162882),(334,p 0x2e5a0e44731439881cc3162882),(333,p 0x2e5a0e447314398818c3162882),(333,p 0x890838f18c5122082)] [])
theorem t36017_ok : checkTreeNode 12 85 9 [1,0,5,6,8,0,4,0,3,7,2] [] [] t36017 = true := by
  decide +kernel
def t36016 : CertTree := (.conflictDup 0 2 9 11)
theorem t36016_ok : checkTreeNode 12 85 9 [1,8,5,6,0,0,4,0,3,7,2] [] [] t36016 = true := by
  decide +kernel
def t36015 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t36015_ok : checkTreeNode 12 85 9 [1,0,5,6,0,0,4,0,3,7,2] [8] [] t36015 = true := by
  decide +kernel
def t36014 : CertTree := (.conflictDup 1 3 8 10)
theorem t36014_ok : checkTreeNode 12 85 9 [1,6,5,0,0,0,4,0,3,8,2] [] [] t36014 = true := by
  decide +kernel
def t36013 : CertTree := (.conflictDup 1 3 7 9)
theorem t36013_ok : checkTreeNode 12 85 9 [1,6,5,0,0,0,4,8,3,0,2] [] [] t36013 = true := by
  decide +kernel
def t36012 : CertTree := (.conflictDup 0 3 5 7)
theorem t36012_ok : checkTreeNode 12 85 9 [1,6,5,0,0,8,4,0,3,0,2] [] [] t36012 = true := by
  decide +kernel
def t36011 : CertTree := (.branch false t66947 [(3,t66948),(5,t66949),(7,t66950),(9,t66951)])
theorem t36011_ok : checkTreeNode 12 85 9 [1,6,5,0,8,0,4,0,3,0,2] [] [] t36011 = true := by
  dsimp only [t36011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66947_ok,t66948_ok,t66949_ok,t66950_ok,t66951_ok]
  decide +kernel
def t36010 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t36010_ok : checkTreeNode 12 85 9 [1,6,5,8,0,0,4,0,3,0,2] [] [] t36010 = true := by
  decide +kernel
def t36009 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t36009_ok : checkTreeNode 12 85 9 [1,6,5,0,0,0,4,0,3,0,2] [8] [] t36009 = true := by
  decide +kernel
def t18331 : CertTree := (.conflictDup 6 8 8 11)
theorem t18331_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,4,7,3,6,2] [] [] t18331 = true := by
  decide +kernel
def t18330 : CertTree := (.conflictDup 5 7 8 11)
theorem t18330_ok : checkTreeNode 12 85 8 [1,0,0,5,0,7,4,0,3,6,2] [] [] t18330 = true := by
  decide +kernel
def t18329 : CertTree := (.dual 10000 [(217,p 0x5cb41c98e62873107962882),(870,p 0x5cb41c88e62873105922082),(109,p 0x3c631438a1082),(1413,p 0x631838a1082)] [])
theorem t18329_ok : checkTreeNode 12 85 8 [1,0,0,5,7,0,4,0,3,6,2] [] [] t18329 = true := by
  decide +kernel
def t18328 : CertTree := (.dual 9998 [(357,p 0x5cb41c99e394818a3162882),(714,p 0x5cb41c89e394814a3122082),(358,p 0xf14a50a1082),(1071,p 0xd14a50a1082)] [])
theorem t18328_ok : checkTreeNode 12 85 8 [1,0,7,5,0,0,4,0,3,6,2] [] [] t18328 = true := by
  decide +kernel
def t18327 : CertTree := (.conflictDup 0 2 9 11)
theorem t18327_ok : checkTreeNode 12 85 8 [1,7,0,5,0,0,4,0,3,6,2] [] [] t18327 = true := by
  decide +kernel
def t18326 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t18326_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,4,0,3,6,2] [7] [] t18326 = true := by
  decide +kernel
def t18325 : CertTree := (.conflictDup 5 7 8 10)
theorem t18325_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,4,0,3,7,2] [] [] t18325 = true := by
  decide +kernel
def t18324 : CertTree := (.conflictDup 5 7 7 9)
theorem t18324_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,4,7,3,0,2] [] [] t18324 = true := by
  decide +kernel
def t18323 : CertTree := (.dual 10003 [(199,p 0x172d492e5a0e2d0616828a41079e3882),(397,p 0x172d492e5a0e250612828841079e3882),(1060,p 0xb96a48842038a1082)] [])
theorem t18323_ok : checkTreeNode 12 85 8 [1,0,0,5,7,6,4,0,3,0,2] [] [] t18323 = true := by
  decide +kernel
def t18322 : CertTree := (.branch false t36052 [(1,t36053),(4,t36054),(7,t36055),(9,t36056)])
theorem t18322_ok : checkTreeNode 12 85 8 [1,0,7,5,0,6,4,0,3,0,2] [] [] t18322 = true := by
  dsimp only [t18322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36052_ok,t36053_ok,t36054_ok,t36055_ok,t36056_ok]
  decide +kernel
def t18321 : CertTree := (.advance 0 2 t36051)
theorem t18321_ok : checkTreeNode 12 85 8 [1,7,0,5,0,6,4,0,3,0,2] [] [] t18321 = true := by
  dsimp only [t18321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36051_ok]
  decide +kernel
def t18320 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t18320_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,4,0,3,0,2] [7] [] t18320 = true := by
  decide +kernel
def t18319 : CertTree := (.branch false t36046 [(1,t36047),(2,t36048),(5,t36049),(7,t36050)])
theorem t18319_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,4,0,3,7,2] [] [] t18319 = true := by
  dsimp only [t18319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36046_ok,t36047_ok,t36048_ok,t36049_ok,t36050_ok]
  decide +kernel
def t18318 : CertTree := (.conflictDup 3 5 6 8)
theorem t18318_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,4,7,3,0,2] [] [] t18318 = true := by
  decide +kernel
def t18317 : CertTree := (.conflictDup 3 5 5 7)
theorem t18317_ok : checkTreeNode 12 85 8 [1,0,0,5,6,7,4,0,3,0,2] [] [] t18317 = true := by
  decide +kernel
def t18316 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18316_ok : checkTreeNode 12 85 8 [1,0,7,5,6,0,4,0,3,0,2] [] [] t18316 = true := by
  decide +kernel
def t18315 : CertTree := (.advance 0 2 t36045)
theorem t18315_ok : checkTreeNode 12 85 8 [1,7,0,5,6,0,4,0,3,0,2] [] [] t18315 = true := by
  dsimp only [t18315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36045_ok]
  decide +kernel
def t18314 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t18314_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,4,0,3,0,2] [7] [] t18314 = true := by
  decide +kernel
def t18313 : CertTree := (.branch false t36040 [(1,t36041),(4,t36042),(5,t36043),(7,t36044)])
theorem t18313_ok : checkTreeNode 12 85 8 [1,0,6,5,0,0,4,0,3,7,2] [] [] t18313 = true := by
  dsimp only [t18313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36040_ok,t36041_ok,t36042_ok,t36043_ok,t36044_ok]
  decide +kernel
def t18312 : CertTree := (.conflictDup 2 4 6 8)
theorem t18312_ok : checkTreeNode 12 85 8 [1,0,6,5,0,0,4,7,3,0,2] [] [] t18312 = true := by
  decide +kernel
def t18311 : CertTree := (.conflictDup 2 4 5 7)
theorem t18311_ok : checkTreeNode 12 85 8 [1,0,6,5,0,7,4,0,3,0,2] [] [] t18311 = true := by
  decide +kernel
def t18310 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18310_ok : checkTreeNode 12 85 8 [1,0,6,5,7,0,4,0,3,0,2] [] [] t18310 = true := by
  decide +kernel
def t18309 : CertTree := (.dual 10002 [(556,p 0x172d492e4a0e4cf18a40c51852882942),(1111,p 0x2e5a924c941c79a2948),(555,p 0x2e5a9244841c79a2948)] [])
theorem t18309_ok : checkTreeNode 12 85 8 [1,7,6,5,0,0,4,0,3,0,2] [] [] t18309 = true := by
  decide +kernel
def t18308 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394818a3162882),(1,p 0x2e5a925c941c89e314814a3122082),(2,p 0x172d492e420e44f18a4122082),(3,p 0x172d4922420e3cd14a40e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t18308_ok : checkTreeNode 12 85 8 [1,0,6,5,0,0,4,0,3,0,2] [7] [] t18308 = true := by
  decide +kernel
def t18307 : CertTree := (.branch false t36034 [(2,t36035),(4,t36036),(5,t36037),(7,t36038),(9,t36039)])
theorem t18307_ok : checkTreeNode 12 85 8 [1,6,0,5,0,0,4,0,3,0,2] [] [] t18307 = true := by
  dsimp only [t18307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36034_ok,t36035_ok,t36036_ok,t36037_ok,t36038_ok,t36039_ok]
  decide +kernel
def t18306 : CertTree := (.conflictDup 6 8 8 11)
theorem t18306_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,4,7,3,6,2] [] [] t18306 = true := by
  decide +kernel
def t18305 : CertTree := (.conflictDup 5 7 8 11)
theorem t18305_ok : checkTreeNode 12 85 8 [1,0,5,0,0,7,4,0,3,6,2] [] [] t18305 = true := by
  decide +kernel
def t18304 : CertTree := (.advance 9 11 t36033)
theorem t18304_ok : checkTreeNode 12 85 8 [1,0,5,0,7,0,4,0,3,6,2] [] [] t18304 = true := by
  dsimp only [t18304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36033_ok]
  decide +kernel
def t18303 : CertTree := (.advance 9 11 t36032)
theorem t18303_ok : checkTreeNode 12 85 8 [1,0,5,7,0,0,4,0,3,6,2] [] [] t18303 = true := by
  dsimp only [t18303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36032_ok]
  decide +kernel
def t18302 : CertTree := (.conflictDup 0 2 9 11)
theorem t18302_ok : checkTreeNode 12 85 8 [1,7,5,0,0,0,4,0,3,6,2] [] [] t18302 = true := by
  decide +kernel
def t18301 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t18301_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,4,0,3,6,2] [7] [] t18301 = true := by
  decide +kernel
def t18300 : CertTree := (.conflictDup 5 7 8 10)
theorem t18300_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,4,0,3,7,2] [] [] t18300 = true := by
  decide +kernel
def t18299 : CertTree := (.conflictDup 5 7 7 9)
theorem t18299_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,4,7,3,0,2] [] [] t18299 = true := by
  decide +kernel
def t18298 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18298_ok : checkTreeNode 12 85 8 [1,0,5,0,7,6,4,0,3,0,2] [] [] t18298 = true := by
  decide +kernel
def t18297 : CertTree := (.branch false t36027 [(1,t36028),(4,t36029),(7,t36030),(9,t36031)])
theorem t18297_ok : checkTreeNode 12 85 8 [1,0,5,7,0,6,4,0,3,0,2] [] [] t18297 = true := by
  dsimp only [t18297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36027_ok,t36028_ok,t36029_ok,t36030_ok,t36031_ok]
  decide +kernel
def t18296 : CertTree := (.advance 0 2 t36026)
theorem t18296_ok : checkTreeNode 12 85 8 [1,7,5,0,0,6,4,0,3,0,2] [] [] t18296 = true := by
  dsimp only [t18296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36026_ok]
  decide +kernel
def t18295 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t18295_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,4,0,3,0,2] [7] [] t18295 = true := by
  decide +kernel
def t18294 : CertTree := (.branch false t36021 [(1,t36022),(3,t36023),(5,t36024),(7,t36025)])
theorem t18294_ok : checkTreeNode 12 85 8 [1,0,5,0,6,0,4,0,3,7,2] [] [] t18294 = true := by
  dsimp only [t18294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36021_ok,t36022_ok,t36023_ok,t36024_ok,t36025_ok]
  decide +kernel
def t18293 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t18293_ok : checkTreeNode 12 85 8 [1,0,5,0,6,0,4,7,3,0,2] [] [] t18293 = true := by
  decide +kernel
def t18292 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18292_ok : checkTreeNode 12 85 8 [1,0,5,0,6,7,4,0,3,0,2] [] [] t18292 = true := by
  decide +kernel
def t18291 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18291_ok : checkTreeNode 12 85 8 [1,0,5,7,6,0,4,0,3,0,2] [] [] t18291 = true := by
  decide +kernel
def t18290 : CertTree := (.advance 0 2 t36020)
theorem t18290_ok : checkTreeNode 12 85 8 [1,7,5,0,6,0,4,0,3,0,2] [] [] t18290 = true := by
  dsimp only [t18290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36020_ok]
  decide +kernel
def t18289 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t18289_ok : checkTreeNode 12 85 8 [1,0,5,0,6,0,4,0,3,0,2] [7] [] t18289 = true := by
  decide +kernel
def t18288 : CertTree := (.branch false t36015 [(1,t36016),(4,t36017),(5,t36018),(7,t36019)])
theorem t18288_ok : checkTreeNode 12 85 8 [1,0,5,6,0,0,4,0,3,7,2] [] [] t18288 = true := by
  dsimp only [t18288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36015_ok,t36016_ok,t36017_ok,t36018_ok,t36019_ok]
  decide +kernel
def t18287 : CertTree := (.conflictDup 2 4 6 8)
theorem t18287_ok : checkTreeNode 12 85 8 [1,0,5,6,0,0,4,7,3,0,2] [] [] t18287 = true := by
  decide +kernel
def t18286 : CertTree := (.conflictDup 2 4 5 7)
theorem t18286_ok : checkTreeNode 12 85 8 [1,0,5,6,0,7,4,0,3,0,2] [] [] t18286 = true := by
  decide +kernel
def t18285 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t18285_ok : checkTreeNode 12 85 8 [1,0,5,6,7,0,4,0,3,0,2] [] [] t18285 = true := by
  decide +kernel
def t18284 : CertTree := (.dual 10002 [(556,p 0x172d492e4a0e4cf18a40c51852882942),(1111,p 0x2e5a924c941c79a2948),(555,p 0x2e5a9244841c79a2948)] [])
theorem t18284_ok : checkTreeNode 12 85 8 [1,7,5,6,0,0,4,0,3,0,2] [] [] t18284 = true := by
  decide +kernel
def t18283 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394818a3162882),(1,p 0x2e5a925c941c89e314814a3122082),(2,p 0x172d492e420e44f18a4122082),(3,p 0x172d4922420e3cd14a40e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t18283_ok : checkTreeNode 12 85 8 [1,0,5,6,0,0,4,0,3,0,2] [7] [] t18283 = true := by
  decide +kernel
def t18282 : CertTree := (.branch false t36009 [(3,t36010),(4,t36011),(5,t36012),(7,t36013),(9,t36014)])
theorem t18282_ok : checkTreeNode 12 85 8 [1,6,5,0,0,0,4,0,3,0,2] [] [] t18282 = true := by
  dsimp only [t18282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36009_ok,t36010_ok,t36011_ok,t36012_ok,t36013_ok,t36014_ok]
  decide +kernel
def t8582 : CertTree := (.branch false t18326 [(1,t18327),(2,t18328),(4,t18329),(5,t18330),(7,t18331)])
theorem t8582_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,4,0,3,6,2] [] [] t8582 = true := by
  dsimp only [t8582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18326_ok,t18327_ok,t18328_ok,t18329_ok,t18330_ok,t18331_ok]
  decide +kernel
def t8581 : CertTree := (.dual 10001 [(625,p 0x2e5a922d4816a3934472906962882),(156,p 0x2e5a922d4816a3913c62904922082),(313,p 0x172d4916a4113c62904922082),(156,p 0x172d4916a4112c52904922082),(469,p 0x16a50d14a50a1082)] [])
theorem t8581_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,4,6,3,0,2] [] [] t8581 = true := by
  decide +kernel
def t8580 : CertTree := (.branch false t18320 [(1,t18321),(2,t18322),(4,t18323),(7,t18324),(9,t18325)])
theorem t8580_ok : checkTreeNode 12 85 7 [1,0,0,5,0,6,4,0,3,0,2] [] [] t8580 = true := by
  dsimp only [t8580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18320_ok,t18321_ok,t18322_ok,t18323_ok,t18324_ok,t18325_ok]
  decide +kernel
def t8579 : CertTree := (.branch false t18314 [(1,t18315),(2,t18316),(5,t18317),(7,t18318),(9,t18319)])
theorem t8579_ok : checkTreeNode 12 85 7 [1,0,0,5,6,0,4,0,3,0,2] [] [] t8579 = true := by
  dsimp only [t8579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18314_ok,t18315_ok,t18316_ok,t18317_ok,t18318_ok,t18319_ok]
  decide +kernel
def t8578 : CertTree := (.branch false t18308 [(1,t18309),(4,t18310),(5,t18311),(7,t18312),(9,t18313)])
theorem t8578_ok : checkTreeNode 12 85 7 [1,0,6,5,0,0,4,0,3,0,2] [] [] t8578 = true := by
  dsimp only [t8578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18308_ok,t18309_ok,t18310_ok,t18311_ok,t18312_ok,t18313_ok]
  decide +kernel
def t8577 : CertTree := (.advance 0 2 t18307)
theorem t8577_ok : checkTreeNode 12 85 7 [1,6,0,5,0,0,4,0,3,0,2] [] [] t8577 = true := by
  dsimp only [t8577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18307_ok]
  decide +kernel
def t8576 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t8576_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,4,0,3,0,2] [6] [] t8576 = true := by
  decide +kernel
def t8575 : CertTree := (.branch false t18301 [(1,t18302),(3,t18303),(4,t18304),(5,t18305),(7,t18306)])
theorem t8575_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,4,0,3,6,2] [] [] t8575 = true := by
  dsimp only [t8575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18301_ok,t18302_ok,t18303_ok,t18304_ok,t18305_ok,t18306_ok]
  decide +kernel
def t8574 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t8574_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,4,6,3,0,2] [] [] t8574 = true := by
  decide +kernel
def t8573 : CertTree := (.branch false t18295 [(1,t18296),(3,t18297),(4,t18298),(7,t18299),(9,t18300)])
theorem t8573_ok : checkTreeNode 12 85 7 [1,0,5,0,0,6,4,0,3,0,2] [] [] t8573 = true := by
  dsimp only [t8573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18295_ok,t18296_ok,t18297_ok,t18298_ok,t18299_ok,t18300_ok]
  decide +kernel
def t8572 : CertTree := (.branch false t18289 [(1,t18290),(3,t18291),(5,t18292),(7,t18293),(9,t18294)])
theorem t8572_ok : checkTreeNode 12 85 7 [1,0,5,0,6,0,4,0,3,0,2] [] [] t8572 = true := by
  dsimp only [t8572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18289_ok,t18290_ok,t18291_ok,t18292_ok,t18293_ok,t18294_ok]
  decide +kernel
def t8571 : CertTree := (.branch false t18283 [(1,t18284),(4,t18285),(5,t18286),(7,t18287),(9,t18288)])
theorem t8571_ok : checkTreeNode 12 85 7 [1,0,5,6,0,0,4,0,3,0,2] [] [] t8571 = true := by
  dsimp only [t8571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18283_ok,t18284_ok,t18285_ok,t18286_ok,t18287_ok,t18288_ok]
  decide +kernel
def t8570 : CertTree := (.advance 0 2 t18282)
theorem t8570_ok : checkTreeNode 12 85 7 [1,6,5,0,0,0,4,0,3,0,2] [] [] t8570 = true := by
  dsimp only [t8570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18282_ok]
  decide +kernel
def t8569 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t8569_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,4,0,3,0,2] [6] [] t8569 = true := by
  decide +kernel
def t3217 : CertTree := (.branch false t8576 [(1,t8577),(2,t8578),(4,t8579),(5,t8580),(7,t8581),(9,t8582)])
theorem t3217_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,4,0,3,0,2] [] [] t3217 = true := by
  dsimp only [t3217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8576_ok,t8577_ok,t8578_ok,t8579_ok,t8580_ok,t8581_ok,t8582_ok]
  decide +kernel
def t3216 : CertTree := (.branch false t8569 [(1,t8570),(3,t8571),(4,t8572),(5,t8573),(7,t8574),(9,t8575)])
theorem t3216_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,4,0,3,0,2] [] [] t3216 = true := by
  dsimp only [t3216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8569_ok,t8570_ok,t8571_ok,t8572_ok,t8573_ok,t8574_ok,t8575_ok]
  decide +kernel
end Pure12L85
